from ellipsoid import *
from approx import oracle
from random import Random

def positive(A):
    while A:
        assert A[0][0]>0
        A=[[A[i][j]-A[i][0]*A[0][j]/A[0][0] for j in range(1,len(A))]
           for i in range(1,len(A))]

def test():
    rng=Random(2026)
    for n in (2,3,5):
        c=[F(1,2*n)]*n
        A=[[F(i==j) for j in range(n)] for i in range(n)]
        for t in range(32):
            g=[F(rng.randint(-23,23),rng.randint(1,23)) for _ in range(n)]
            v=[dot(row,g) for row in A]
            q=dot(v,g)
            old=A
            c,A=update(c,A,g,t)
            D=F(1,64*n*n)
            ideal=[[F(n*n,n*n-1)*(old[i][j]-2*v[i]*v[j]/((n+1)*q)) for j in range(n)] for i in range(n)]
            positive([[A[i][j]-(1+2*D)**2*ideal[i][j]+F(i==j,2**(4*t+140)) for j in range(n)] for i in range(n)])
            positive([[A[i][j]-F(i==j,4**(t+1)) for j in range(n)] for i in range(n)])
    print("PASS 96 anisotropic exact shape tests")
    for n in (1,2,3):
        goal=[F(1,20*n)]*n
        def q(c):
            v=[x-y for x,y in zip(c,goal)]
            return None if dot(v,v)<=F(1,10000) else v
        x,s=search(n,F(1,100),q)
        assert x is not None and q(x) is None
        print("ball",n,s)
    for n in (1,2):
        x,s=search(n,F(1,8),lambda c:[F(1)]*n)
        assert x is None and s['steps']==s['limit']
        print("exhausted",n,s)
    for it in range(10):
        rows=[tuple(map(F,(i+1,2,i*it,it%3,(it+1)%3))) for i in range(2)]
        args=rows,F(1),F(1+it,1),F(1,4)
        assert oracle(*args)[0]==decide(*args,early_exit=False)[0]
    print("PASS 10 full integer DP comparisons")
    for types,e in [([(1,1,0)],F(1,10)), ([(1,1,0),(2,2,3)],F(1,2)), ([(1,1,2),(1,3,5),(2,1,0)],F(3,4))]:
        rows,lo,hi,h=optimize(types,1,1,e)
        print("solution",len(types),e,lo,hi,"trials",len(h),"steps",sum(s["steps"] for _,s in h),"fresh cuts",sum(s["new_cuts"] for _,s in h))
        assert sum(u+v for _,_,_,u,v in rows)==1
        assert all(min(u,v)>=0 for _,_,_,u,v in rows)
        assert decide(rows,F(1),h[-1][0],e/10,False)[0]<=0
        if len(types)==1:
            # Silence and d=1 minimize the max of 1+(2v-1)^2 and 1+v^2 at 1/3.
            assert lo<=F(10,9)<=hi
        else:
            from separate import separate
            assert separate([(1,a,w,k,v) for w,a,k,u,v in rows],1,1,hi)[0]<=0
if __name__=="__main__":
    if not __debug__: raise RuntimeError("Enable assertions")
    test()

