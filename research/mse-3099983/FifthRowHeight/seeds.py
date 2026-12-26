"""Convert Egense's 71 public compact records into 426 four-by-five seeds."""
from math import isqrt
from itertools import combinations
def grids(table):
    assert len(table)==71
    for A,B in table:
        assert len(A)==len(set(A))==4 and len(B)==len(set(B))==6 and A[0]==B[0]
        assert min(A)>0 and min(B)>0 and sorted(B)==list(B)
        u=[x*x-A[0]**2 for x in A]
        for c in combinations(B,5):
            out=[]
            for x in u:
                v=[isqrt(x+b*b) for b in c]
                assert all(t*t==x+b*b for t,b in zip(v,c)),[A,B]
                out.extend(v)
            assert min(out)>0 and max(out)<2**63
            yield [*u,*[b*b for b in c],*out]
def generate(table):
    d=list(grids(table))
    with open("records.txt","w") as f:
        for x in d:print(*x,file=f)
    print("Validated",len(d),"four-by-five input records.")

def read_table():
    import re, html
    from urllib.request import urlopen,Request
    url='https://www.thomas-egense.dk/math/constructing_magic_squares_of_squares_from_mols.html'
    text=html.unescape(urlopen(Request(url,headers={'User-Agent':'square additive grid follow-up'}),timeout=30).read().decode('utf-8',errors='replace'))
    text=re.sub(r'<[^>]+>',' ',text)
    compact=re.compile(r"\[([\d ,\s]+)\]\s*\[([\d ,\s]+)\]")
    parse=lambda t:[int(k) for k in t.split(',')]
    pairs=[(parse(A),parse(B)) for A,B in compact.findall(text) if not re.search(r'\d\s+\d',A+','+B)]
    return sorted({(tuple(x),tuple(y))for x,y in pairs if len(x)==4 and len(y)==6 and x[0]==y[0]})
if __name__=="__main__":
    if not __debug__:raise SystemExit("Assertions required.")
    generate(read_table())
