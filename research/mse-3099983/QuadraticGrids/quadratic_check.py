"""Short checks for algebraic identities in Quadratics.md and FourByFive.md.
Run in a standard Python environment with SymPy and assertions enabled.
This checks identities, not the structural steps of the paper proofs.
"""
import sympy as sp

def eq(a,b):
    assert sp.cancel(a-b)==0,sp.factor(a-b)

def check_trace():
    A=sp.diag(1,-1,0)
    D,t,u,v=sp.symbols('D t u v')
    def form(d,b,r,s):
        return sp.Matrix([[(d+1)/2,b,-r],[b,(d-1)/2,-s],[r,s,-d]])
    B=form(D,t,u,v)
    eq((A*B).trace(),1)
    eq((A*B*A*B).trace(),(D**2+1)/2-2*t**2)
    eq((A*B**2).trace()-(A**2*B).trace(),v**2-u**2)
    for s in (1,-1):
        R=B.subs(v,s*u)
        H=3*D**2+4*t*t-3
        eq(2*((R**2).trace()-2),H-8*u**2)
        eq(-8*sp.expand(R.det()).subs(u**2,H/8),2*s*t*H-D*(D**2+12*t**2-1))
        x=2*s*t-D
        eq(x**3-3*x-2*D,2*s*t*H-D*(D**2+12*t**2-1))
    x,y=sp.symbols('x y')
    def U(x):return (x**2-3)*(x**2-1)**2/8
    def M(x,u,s):
        d=(x**3-3*x)/2
        t=s*x*(x**2-1)/4
        eq(2*s*t-d,x)
        eq(3*d*d+4*t*t-3,8*U(x))
        return form(d,t,u,s*u)
    for s in (1,-1):
        for eta in (1,-1):
            B=M(x,u,s)
            row=(B-eta*sp.eye(3))[0,:]-s*(B-eta*sp.eye(3))[1,:]
            v1=sp.Matrix([x+2*eta+1,s*(x+2*eta-1),0])
            eq((row*v1)[0],0)
            a=sp.Matrix([y+2*eta+1,y+2*eta-1])
            det=sp.Matrix.hstack(v1[:2,:],a).det()
            eq(det,2*(y-x) if s==1 else 2*((x+2*eta)*(y+2*eta)-1))
    eq((M(x,u,1)*M(x,-u,1)).trace().expand().subs(u**2,U(x)),2+8*U(x))
    print("Trace and determinant identities verified.")

def check_mixed():
    x,t,A,C,D=sp.symbols('x t A C D')
    G=C*x**3+(1+A*C-t*C**2-D)*x**2+(A-2*t*C)*x-t
    eq(G,x**2*((1/x+C)*(x+A-t*(1/x+C))-D))
    a,b,c=sp.symbols('a b c')
    r=t/(a*b*c)
    k=2*t*r+r*(a*b+a*c+b*c)
    z=1+k*r-t*r*r+r*(a+b+c)
    eq(G.subs({A:k,C:r,D:z}),r*(x-a)*(x-b)*(x-c))
    eq(z.subs(t,1),(1+1/(a*b))*(1+1/(b*c))*(1+1/(a*c)))
    S,L=sp.symbols('S L')
    h={t:1,b:1,c:1/a}
    value=a+2+1/a
    eq(k.subs(h),value+1);eq(r.subs(h),1);eq(z.subs(h),2*value)
    R=(2*L**2+(S+1)*L)/(2*L**2-1)
    p=-4*L**3+L**2*S**2-5*L**2-2*L*S-S**2-S+1
    q=((S+1)*L+1)**2*(L**2-1)-2*S*(2*L**2-1)**2
    eq((L/R+(L-1/L)*R-2*L-1)*(S+1+2*L)*(2*L**2-1),p)
    eq(((R-1)**2*(L**2-1)-2*S)*(2*L**2-1)**2,q)
    eq(L**2*p.subs(S,L+2+1/L),(L+1)*(L**2-2*L-1)*(L**3+L**2+2*L+1))
    V=2*L**3+3*L**2+2*L+1; W=3*L**2-2*L-2
    eq(q-L**2*p,(2*L**2-1)*(V-S*W))
    eq(W**2*p.subs(S,V/W),(L-5)*(L+1)*(2*L**2-1)**2*(L**2-2*L-1))
    eq((V/W).subs(L,5),sp.Rational(16,3))
    eq((V/W).subs(L,1+sp.sqrt(2)),2+2*sp.sqrt(2))
    print("Column and elimination identities verified.")

def check_real_family():
    u,v=sp.symbols('u v')
    a=1+sp.sqrt(2);b=sp.sqrt(2)-1;R=sp.sqrt(2*a)
    f=u*u-v*v;g=2*u*v;h=u*u+v*v
    A=[k*f*f+g*g/k for k in (a,sp.Integer(1),b)]+[2*a*(h*h+f*g)+2*R*(f+g)*h]
    B=[2*f*g,-2*f*g,-b*h*h,a*a*f*f+g*g+4*sp.sqrt(a)*f*h,
       f*f+a*a*g*g+4*sp.sqrt(a)*g*h]
    rows=[]
    for k,j in zip((a,sp.Integer(1),b),(sp.sqrt(2)*f,sp.sqrt(1-b)*h,sp.sqrt(2)*g)):
        z=sp.sqrt(1+1/k);w=sp.sqrt(1+k)
        rows.append([sp.sqrt(k)*f+g/sp.sqrt(k),sp.sqrt(k)*f-g/sp.sqrt(k),j,
                     2*sp.sqrt(a)*f/z+z*h,2*sp.sqrt(a)*g/w+w*h])
    rows.append([sp.sqrt(a+1)*(f+g)+sp.sqrt(a-1)*h,sp.sqrt(a-1)*(f+g)+sp.sqrt(a+1)*h,
                 sp.sqrt(a)*(f+g)+sp.sqrt(2)*h,a*f+g+R*h,f+a*g+R*h])
    for i,row in enumerate(rows):
        for j,q in enumerate(row):
            assert sp.Poly(q*q-A[i]-B[j],u,v,extension=True).is_zero,(i,j)
    F,G=(f+g)/sp.sqrt(2),(f-g)/sp.sqrt(2)
    shift=sp.sqrt(2)*h*h
    columns=[k*F*F+G*G/k-shift for k in (a,sp.Integer(1),b)]+[2*a*(h*h+F*G)+2*R*(F+G)*h-shift]
    swapped=[2*F*G,-2*F*G,-b*h*h,a*a*F*F+G*G+4*sp.sqrt(a)*F*h,
             F*F+a*a*G*G+4*sp.sqrt(a)*G*h]
    newrows=[A[0],A[2],A[1],A[3],2*a*(h*h-f*g)+2*R*(f-g)*h]
    for i,j in enumerate((0,2,1,3)):
        assert sp.Poly(columns[i]-B[j],u,v,extension=True).is_zero
    for x,y in zip(swapped,newrows):
        assert sp.Poly(x+shift-y,u,v,extension=True).is_zero
    print("All 20 real-family identities and the transposed equivalence verified.")

if __name__=="__main__":
    if not __debug__:raise SystemExit("Assertions required.")
    check_trace()
    check_mixed()
    check_real_family()
