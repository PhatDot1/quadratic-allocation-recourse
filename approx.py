"""Exact rational threshold oracle for arbitrary supplied rational plans.
Rows are (weight, relative early price, absolute switching price, early, planned late).
A positive result gives a violating demand and a valid cut. Otherwise the verified
upper ratio is R*(1+eta)^2/(1-eta). Set eta=epsilon/10 for the manuscript scheme.
"""
from fractions import Fraction as F

def local(w,k,v,l,x,M,R):
    z=min(M,max(F(0),(l+k*v-R*(w+k)*x)/(w+(R-1)*(w+k))))
    r=max(F(0),l+k*v-w*z)/(w+k)
    g=w*(r+z)**2+k*(r-v)**2-2*l*r-R*w*(x+z)**2
    return g,z,r

def oracle(rows,M,R,eta):
    rows=[tuple(map(F,row)) for row in rows]
    M,R,eta=map(F,(M,R,eta))
    assert 0<eta<1 and R>=1 and M>0 and rows
    assert all(min(w,a)>0 and min(k,u,v)>=0 for w,a,k,u,v in rows)
    n=len(rows)
    T=sum(v for w,a,k,u,v in rows)
    Q=T+sum(u for w,a,k,u,v in rows)
    assert Q>0
    E=sum(1/(w*a) for w,a,k,u,v in rows)
    L=Q*Q/(E+sum(1/w for w,a,k,u,v in rows))
    H=max(w*M+(w+k)*Q for w,a,k,u,v in rows)
    N=-(-(n+1)*eta.denominator//eta.numerator)
    step=Q/N
    early=sum(w*a*u*u for w,a,k,u,v in rows)
    best=None
    l=F(0)
    while l<=H:
        dp=[F(0)]
        parents=[]
        for w,a,k,u,v in rows:
            vals=[local(w,k,v,l,j*step,M,R) for j in range(N+1)]
            nxt=[]; prev=[]
            for total in range(N+1):
                val,j=max((dp[total-j]+vals[j][0],j)
                          for j in range(max(0,total-len(dp)+1),total+1))
                nxt.append(val); prev.append(j)
            parents.append(prev)
            dp=nxt
        val,j=max((s+early+2*l*T-R*((N-i)*step)**2/E,i)
                  for i,s in enumerate(dp))
        if best is None or val>best[0]:
            path=[]
            for prev in reversed(parents):
                path.append(prev[j])
                j-=prev[j]
            best=val,l,path[::-1]
        l=l*(1+eta) if l else eta*L/(2*Q)
    val,l,path=best
    demand=[]; cut=[]
    check=early+2*l*T-R*((N-sum(path))*step)**2/E
    for (w,a,k,u,v),j in zip(rows,path):
        g,z,r=local(w,k,v,l,j*step,M,R)
        demand.append(z)
        cut.append((2*w*a*u,2*l+2*k*(v-r)))
        check+=g
    assert check==val
    return val,demand,cut

def evaluate(rows,M,epsilon):
    """Return rigorous lower and upper estimates of the supplied plan ratio."""
    rows=[tuple(map(F,row)) for row in rows]
    epsilon=F(epsilon)
    assert 0<epsilon<=1
    eta=epsilon/10
    R=lo=F(1)
    while True:
        val,d,cut=oracle(rows,M,R,eta)
        if val<=0:
            hi=R*(1+eta)**2/(1-eta)
            assert hi<=(1+epsilon)*lo
            return lo,hi
        lo=R
        R*=1+eta

def smoke():
    from separate import separate
    import random
    rng=random.Random(277)
    eta=F(1,3)
    signs=set()
    for trial in range(12):
        n=2+trial%2
        w=[F(rng.randint(1,6),rng.randint(1,4)) for i in range(n)]
        a=[F(rng.randint(1,5),4) for i in range(n)]
        k=[F(rng.choice([0,1,13,99])) for i in range(n)]
        v=[F(rng.randint(0,6),n*6) for i in range(n)]
        if trial==0:v=[F(0)]*n
        if trial==1:v=[F(1,n)]*n
        E=sum(1/(x*y) for x,y in zip(w,a))
        rows=[(x,y,z,(1-sum(v))/(E*x*y),b) for x,y,z,b in zip(w,a,k,v)]
        M=F(rng.randint(1,4),2)
        R=F(rng.choice([105,125,170,250]),100)
        val,d,cut=oracle(rows,M,R,eta)
        types=[(1,y,x,z,b) for x,y,z,u,b in rows]
        exact=separate(types,1,M,R)[0]
        assert val<=exact
        # The stronger lower sandwich compares *additive gaps* at a scaled R.
        enlarged=R*(1+eta)**2/(1-eta)
        assert val>=(1-eta)*separate(types,1,M,enlarged)[0]
        # A supporting hyperplane must underestimate the surrogate at another plan.
        other=[(w,a,k,u+v,0) for w,a,k,u,v in rows]
        g=oracle(other,M,R,eta)[0]
        assert g>=val+sum((cu-cv)*v for (cu,cv),(_,_,_,_,v) in zip(cut,rows))
        signs.add(val>0)
    assert len(signs)==2
    print("PASS 12 heterogeneous tests, both sandwich inequalities, both oracle outcomes")
if __name__=="__main__":
    if not __debug__: raise RuntimeError("Enable assertions")
    smoke()
    lo,hi=evaluate([(1,1,0,F(1,2),F(1,2))],1,1)
    assert lo<=F(5,4)<=hi
    print("PASS one-resource evaluation",lo,hi)

