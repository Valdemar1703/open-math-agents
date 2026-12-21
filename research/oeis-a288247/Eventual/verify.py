"""Verify the progression theorem in README.md with exact integer operations.

Run with Python 3.10+ and assertions enabled. Use --vertices N to print
the vertices for a single covered order. No dependencies outside Python.
"""
import argparse
from itertools import combinations_with_replacement
import json
from math import gcd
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


def tiles(family, r):
    """Expand a prefix, a repeated block of 2a points and a suffix."""
    for block in family["blocks"]:
        a, b = block["count"]
        points = block["points"]
        assert type(a) is int and type(b) is int
        assert all(len(p) == 6 and all(type(v) is int for v in p) for p in points)

        def shift(i, step=0, move=0):
            return [(k+j*step, j*move, k*r+j*i+c+1,
                     d+e*step, e*move, d*r+e*i+f+1) for k,j,c,d,e,f in points]

        if a == 0:
            assert b == 1
            for point in shift(0):
                yield (point,)
        else:
            assert a > 0 and len(points) == 2
            n = r*a + b
            assert n >= a
            cut = (n-a)//2
            for i in range(cut):
                for point in shift(i):
                    yield (point,)
            yield tuple(p for h in range(a) for p in shift(cut+h, move=a))
            for i in range(cut+a, n):
                for point in shift(i, step=a):
                    yield (point,)


def edge_types(groups):
    """Each edge type occurs once or t+1 times."""
    for group, after in zip(groups, groups[1:] + groups[:1]):
        p = group[0]
        a, _, c, d, _, f = after[0]
        target = a, 0, c, d, 0, f
        if len(group) == 1:
            yield p, target, False
        else:
            a, b, c, d, e, f = p
            assert target == (a+b, 0, c+b, d+e, 0, f+e)
            for x, y in zip(group,group[1:]):
                yield x, y, True
            yield group[-1], (a,b,c+b,d,e,f+e), True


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
    linear = [v-constant for v in values[1:n+1]]
    quadratic = []
    for (i,j), v in zip(pairs, values[n+1:]):
        diff = v - values[i+1] - values[j+1] + constant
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
            g = gcd(*(row[k]-rows[0][k] for row in rows[1:n+1]))
            assert g and rows[0][k] % g != 0
    _, _, D, T, T1, S, S1, u, v, w, z = signs
    assert D
    assert u == v == 0 or w == z == 0 or (T and T == T1) or (S and S == S1)


def verify(family):
    step, offset = family["order"]
    r = family["min_r"]
    assert type(step) is int and step in (12,72) and type(r) is int and type(offset) is int
    original = step*r + offset
    if any(a*r + b < a for a,b in (block["count"] for block in family["blocks"])):
        finite_example(original, list(vertices(family,r)))
        r += 1
    start = step*r + offset
    groups = list(tiles(family,r))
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
        assert pts == [at(p,t,i) for B in groups for i in range(t+1 if len(B)>1 else 1) for p in B]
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
    print(f"Verified {start} + {step}t in {count} regions.", flush=True)
    return original, step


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
        tails = [verify(f) for f in families]
        threshold = [None]*72
        for start, step in tails:
            assert 72 % step == 0
            for n in range(start,start+72,step):
                old = threshold[n % 72]
                if old is None or n < old:
                    threshold[n % 72] = n
        assert None not in threshold
        assert max(threshold)-72 <= 404
        assert set(range(16, 67)) <= set(map(int, extra))
        for n, pts in extra.items():
            assert n == str(int(n))
            finite_example(int(n), pts)
        gaps = [n for n in range(16,max(threshold))
                if n < threshold[n % 72] and str(n) not in extra]
        assert len(gaps) == 121 and min(gaps) == 67 and max(gaps) == 240
        print("Number of gaps", len(gaps))
        print("Uncovered from 16 on", gaps)
        print("All orders from", max(gaps,default=15)+1, "verified.")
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
