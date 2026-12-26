"""Read the 71 six-column grids back from the five-column records."""
from pathlib import Path

def read():
    rdata=[list(map(int,l.split()))[9:]for l in Path('records.txt').read_text().splitlines()]
    assert len(rdata)==426
    for j in range(71):
        k=6*j
        t=[[rdata[k][5*i]]+rdata[k+5][5*i:5*i+5] for i in range(4)]
        assert all(t[i][l]<t[i][l+1]for i in range(4)for l in range(5))
        assert all([a for row in t for col,a in enumerate(row)if col!=j]==rdata[k+5-j]for j in range(6))
        yield t
