"""Verify the progression theorem in README.md with exact integer operations.

Run with Python 3.10+ and assertions enabled. Use --vertices N to print
the vertices for a single covered order. No dependencies outside Python.
"""
import argparse
from itertools import combinations_with_replacement
import json
from pathlib import Path


def sub(a, b):
    return a[0] - b[0], a[1] - b[1]


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def at(p, t, i):
    a, b, c, d, e, f = p
    return a*t + b*i + c, d*t + e*i + f


def vertices(family, r):
    assert r >= family["min_r"]
    for block in family["blocks"]:
        a, b = block["count"]
        for i in range(a*r + b):
            for point in block["points"]:
                x, y = at(point, r, i)
                yield x + 1, y + 1


def tiles(family):
    """Expand fixed prefixes and suffixes around one growing pair per run."""
    r = family["min_r"]
    for block in family["blocks"]:
        growth, length = block["count"]
        points = block["points"]
        assert all(len(p) == 6 and all(type(v) is int for v in p) for p in points)

        def shift(i, step=0, move=0):
            # Put r+t for the parameter and i+step*t+move*j for the run index.
            return [(a+b*step, b*move, a*r+b*i+c+1,
                     d+e*step, e*move, d*r+e*i+f+1) for a,b,c,d,e,f in points]

        if growth == 0:
            assert length == 1
            for point in shift(0):
                yield (point,)
        else:
            assert growth == 1 and len(points) == 2
            m = r + length - 1
            assert m >= 0
            cut = m // 2
            for i in range(cut):
                for point in shift(i):
                    yield (point,)
            yield tuple(shift(cut, move=1))
            for i in range(cut+1, m+1):
                for point in shift(i, step=1):
                    yield (point,)


def edge_types(groups):
    """Return pairs of affine endpoints and whether the edge index varies."""
    for group, after in zip(groups, groups[1:] + groups[:1]):
        p = group[0]
        a, _, c, d, _, f = after[0]
        target = a, 0, c, d, 0, f
        if len(group) == 1:
            yield p, target, False
        else:
            a, b, c, d, e, f = p
            assert target == (a+b, 0, c+b, d+e, 0, f+e)
            yield p, group[1], True
            yield group[1], (a,b,c+b,d,e,f+e), True


def regions(first, second, same):
    """Return the number of free nonnegative gaps and the map to (t,i,j)."""
    if not first and not second:
        yield 1, lambda a: (a, 0, 0)
    elif not (first and second):
        def place(t, i):
            return (t,i,0) if first else (t,0,i)
        yield 0, lambda: place(0,0)
        yield 1, lambda a: place(a+1,0)
        yield 1, lambda a: place(a+1,a+1)
        yield 2, lambda a,b: place(a+b+2,a+1)
    else:
        if not same:
            yield 2, lambda a,b: (a+b,a,a)
        yield 2, lambda a,b: (a+b+1,a,a+1)
        yield 3, lambda a,b,c: (a+b+c+2,a,a+b+2)
        if not same:
            yield 2, lambda a,b: (a+b+1,a+1,a)
            yield 3, lambda a,b,c: (a+b+c+2,a+b+2,a)


def quantities(E, F, t, i, j):
    A, B = at(E[0],t,i), at(E[1],t,i)
    C, G = at(F[0],t,j), at(F[1],t,j)
    u, z, w = sub(B,A), sub(G,C), sub(C,A)
    D, T, S = det(u,z), det(w,z), det(w,u)
    return (*w, D, T, T-D, S, S-D, *sub(B,C), *sub(G,A))


def sign(values, n, pairs):
    """Certify +1, -1 or identically zero for a polynomial of degree at most 2."""
    constant = values[0]
    linear = [2*(v-constant) for v in values[1:n+1]]
    quadratic = []
    for (i,j), v in zip(pairs, values[n+1:]):
        diff = v - values[i+1] - values[j+1] + constant
        if i == j:
            linear[i] -= diff
        quadratic.append(diff)
    if constant > 0 and all(x >= 0 for x in linear+quadratic):
        return 1
    if constant < 0 and all(x <= 0 for x in linear+quadratic):
        return -1
    if all(x == 0 for x in values):
        return 0
    return None


def compare(E, F, n, region):
    pairs = list(combinations_with_replacement(range(n), 2))
    basis = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    samples = [(0,)*n] + basis
    samples += [tuple(x+y for x,y in zip(basis[i],basis[j])) for i,j in pairs]
    rows = [quantities(E,F,*region(*x)) for x in samples]
    signs = [sign(vals,n,pairs) for vals in zip(*rows)]
    for k in (0,1):
        # The two coordinate differences are affine.
        if not signs[k]:
            residue = rows[0][k] % 3
            assert residue and all(row[k] % 3 == residue for row in rows)
    _, _, D, T, T1, S, S1, u, v, w, z = signs
    assert D
    assert u == v == 0 or w == z == 0 or (T and T == T1) or (S and S == S1)


def verify(family):
    step, offset = family["order"]
    r = family["min_r"]
    assert step == 12 and type(r) is int and type(offset) is int
    start = step*r + offset
    groups = list(tiles(family))
    edges = list(edge_types(groups))
    assert len(edges) == start and sum(e[2] for e in edges) == step
    for p, _, moving in edges:
        x, y = at(p,0,0)
        assert 1 <= x <= start and 1 <= y <= start
        for i in range(1+int(moving)):
            dx, dy = sub(at(p,1,i),(x,y))
            assert 0 <= dx <= step and 0 <= dy <= step
    for t in range(4):
        pts = list(vertices(family,r+t))
        assert len(pts) == start + step*t
        assert sum(det(p,q) for p,q in zip(pts,pts[1:]+pts[:1])) == len(pts)-2
    count = 0
    for j, first in enumerate(edges):
        for k in range(j, len(edges)):
            if j == k and not first[2]:
                continue
            second = edges[k]
            for n, region in regions(first[2], second[2], j == k):
                compare(first, second, n, region)
                count += 1
    print(f"Verified {start} + 12t in {count} regions.", flush=True)
    return start


def finite_example(n, pts):
    assert len(pts) == n
    assert all(len(p) == 2 and all(type(x) is int for x in p) for p in pts)
    for k in (0,1):
        assert sorted(p[k] for p in pts) == list(range(1,n+1))
    edges = list(zip(pts,pts[1:]+pts[:1]))
    assert sum(det(p,q) for p,q in edges) == n-2
    for i, (A,B) in enumerate(edges):
        for C,G in edges[i+1:]:
            u, z, w = sub(B,A), sub(G,C), sub(C,A)
            D, T, S = det(u,z), det(w,z), det(w,u)
            assert D
            assert B == C or G == A or T*(T-D) > 0 or S*(S-D) > 0
    print(f"Verified the individual example at {n}.", flush=True)


def main():
    if not __debug__:
        raise SystemExit("Assertions required.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--vertices", type=int)
    args = parser.parse_args()
    families = json.loads(Path(__file__).with_name("families.json").read_text())
    extra = json.loads(Path(__file__).with_name("additional.json").read_text())
    if args.vertices is None:
        assert sorted(map(int, extra)) == [151, 155, 159]
        for n, pts in extra.items():
            finite_example(int(n), pts)
        assert sorted(map(verify, families)) == [154, 158, 162, 163, 167, 171]
        return
    if str(args.vertices) in extra:
        print(json.dumps(extra[str(args.vertices)]))
        return
    for family in families:
        step, offset = family["order"]
        r, rem = divmod(args.vertices - offset, step)
        if rem == 0 and r >= family["min_r"]:
            print(json.dumps(list(vertices(family,r))))
            return
    raise SystemExit("This order is outside the verified orders.")


if __name__ == "__main__":
    main()
