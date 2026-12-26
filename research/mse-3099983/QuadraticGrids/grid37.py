"""Integer three-by-seven family for ThreeBySeven.md. Pure Python."""
from math import gcd

def raw(u,v):
    f=2*u*u-2*u*v-10*v*v
    g=u*u+5*v*v
    h=-u*u-20*u*v+5*v*v
    assert h*h+5*f*f==21*g*g
    out=[]
    for p,q,w,x,y,z,t in [
            (1575*f,630*g,1260*f,1300*f,80*h,3276*g,504*h),
            (945*f,1050*g,840*g,520*f,200*h,2184*g,756*h),
            (630*f,1575*g,315*h,320*f,325*h,2016*g,819*h)]:
        out.append([p+q,p-q,w,x+y,x-y,z+t,z-t])
    for i,z in enumerate([1587600*f*f-705600*g*g,0,-496125*f*f+1378125*g*g]):
        assert all(x*x-y*y==z for x,y in zip(out[i],out[1]))
    return out

def grid(u,v):
    rows=raw(u,v)
    d=gcd(*(a for z in rows for a in z))
    t=sorted(sorted(abs(a)//d for a in row)for row in rows)
    return t

def check():
    # The rectangle errors are homogeneous quartics, so five values
    # at v=1 suffice to check the identities over the integers.
    for u in range(5):raw(u,1)
    t=grid(7,1)
    A=[row[0]**2-t[0][0]**2 for row in t]
    B=[x*x for x in t[0]]
    assert len(set(A))==3 and len(set(B))==7
    assert all(t[i][j]**2==x+y for i,x in enumerate(A)for j,y in enumerate(B))
    assert raw(0,1)[0][0]*raw(7,1)[0][1]!=raw(0,1)[0][1]*raw(7,1)[0][0]
    print("All identities verified. At (7,1) the reduced labels and roots are")
    print(A,B)
    for row in t:print(row)

if __name__=="__main__":
    if not __debug__:raise SystemExit("Assertions required.")
    check()
