"""Verify the integer grids in README.md with exact arithmetic."""
from math import gcd,isqrt

# Each record gives the first column and the rest of the first row of roots.
six = [
    ((94260, 913065, 3576396, 15035340), (480480, 2499420, 4887960, 7478240, 17011680)),
    ((443751, 4522056, 14334264, 23036904), (5724257, 9861663, 10834593, 15954279, 81874023)),
    ((564772, 2240420, 2662105, 11413220), (1000728, 2412072, 3964428, 5723640, 7384572)),
    ((1052520, 17313072, 24918180, 81767280), (8551320, 8585045, 12607896, 15035160, 124869885)),
    ((1705165, 8979432, 21057960, 31832040), (3478475, 7962955, 17370925, 20641075, 108957485)),
    ((3571245, 9109080, 15207320, 50055480), (7107795, 9027885, 18097515, 57845355, 65042517)),
    ((4267704, 1297910691, 1964812344, 3976539336), (691068756, 1295243376, 1444054416, 1957902728, 4004279412)),
    ((7543480, 15499920, 36491280, 411635280), (27087160, 28676795, 42735560, 114971080, 231497672)),
    ((9767520, 100759680, 197024832, 305336745), (52564680, 62810580, 138489480, 252590940, 477839740)),
    ((36078784, 177703416, 225718416, 464803416), (92008735, 237679360, 423691450, 754120640, 1340160640)),
    ((40914720, 157459680, 244872705, 278523168), (78582240, 94081680, 278137440, 328580560, 769527360)),
    ((207898152, 549735648, 997040352, 1999341652), (285909435, 375522840, 866808360, 2733644760, 3159228135)),
]
near = [
    ((765765, 24504480, 94741920, 122362240, 40680640), (43091685, 56020965, 66951885, 9502131)),
    ((1250172, 7094780, 25776828, 44920953, 11684547), (10247160, 22269720, 130131540, 27322680)),
    ((1375596, 2900088, 8501736, 14202648, 543132), (3399651, 5690196, 7454764, 12716244)),
    ((644280, 816312, 1587313, 8860488, 34762), (1694784, 3141216, 4437216, 1152060)),
    ((188100, 2312775, 4718340, 28235900, 5108796), (2884200, 3336300, 17681400, 36295380)),
    ((438840, 785680, 1333080, 5448240, 4028220), (1548360, 2857635, 9526968, 795960)),
    ((3253140, 6494355, 16895340, 98025620, 160892820), (10265040, 19714728, 245279760, 108507960)),
]

def labels(record):
    u,w = record
    v = (u[0],)+w
    t = min(u)**2
    A = tuple(x*x-t for x in u)
    B = tuple(y*y-u[0]**2+t for y in v)
    assert min(A)==0 and min(B)>=0
    assert len(set(A))==len(A) and len(set(B))==len(B)
    return A,B

def grid(record):
    A,B = labels(record)
    H = [[a+b for b in B] for a in A]
    assert len(A)+len(B)==10
    last = len(A)==5
    flat = []
    for i,row in enumerate(H):
        for j,s in enumerate(row):
            root = isqrt(s)
            miss = last and (i,j)==(4,4)
            assert (root*root!=s)==miss
            if not miss: flat.append(root)
    assert gcd(*flat)==1 and len(flat)==len(set(flat))==24 and min(flat)>0
    return tuple(sorted(tuple(sorted(row)) for row in H))

def key(H):
    d = gcd(*(x for row in H for x in row))
    return tuple(sorted(tuple(sorted((x//d)**2 for x in row)) for row in H))

if __name__=="__main__":
    if not __debug__: raise SystemExit("Assertions required.")
    S = {grid(record) for record in six}
    N = {grid(record) for record in near}
    assert len(S)==len(six) and len(N)==len(near)
    print(len(S),"four by six grids and",len(N),"five by five near misses.")
    import sys
    if "--compare" in sys.argv:
        from table import read
        G = {key(H) for H in read()}
        assert len(G)==71 and not (S & G)
        print(len(S|G),"different primitive four by six grids in the combined sets.")
