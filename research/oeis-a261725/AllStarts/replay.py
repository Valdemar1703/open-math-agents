def step(x,B,seen):
    h=B//10
    while h:
        if x//h%10 and x-h not in seen:return x-h
        h//=10
    h=1
    while h<B:
        if x//h%10<9 and x+h not in seen:return x+h
        h*=10
def test(B,x,m):
    seen={x}
    w=x
    while True:
        t=step(w,B,seen)
        if t==None:break
        seen.add(t);w=t
    print(B,x, 'end',w,'count',len(seen),'first miss',next(i for i in range(B) if i not in seen))
    c=1
    while c<B:
        if x<9*c:print('child',x+c, x+c in seen, 'last',w==x+c)
        c*=10
    for blocked in (False,True):
        v=w
        fresh={v}
        if blocked:fresh.add(x)
        while v in seen:
            v=step(v,B,fresh)
            if v==None:break
            fresh.add(v)
        if v==None:
            print(blocked,'no leak')
            continue
        fst=v
        rest=seen.copy()
        path=[]
        while v!=None and v!=m:
            rest.add(v);path.append(v)
            v=step(v,B,rest)
        print(blocked,len(fresh),fst,'recovered?',v==m,'by',len(path),'next',min(set(range(m+2))-rest)if v!=m else '-', 'last',path[-8:])
for a in [(10000,1971,609),(100000,10414,1997),(1000000,100830,9867),(10000000,118614,69965)]:test(*a)
