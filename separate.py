from oracle import F,clip,maximize
from itertools import product

def separate(types,Q,M,R):
    """Rows (count, early relative coefficient a, late weight w, absolute penalty K, plan v).
    Early allocation is optimized given total planned late volume."""
    Q,M,R=map(F,(Q,M,R))
    T=[(n,*map(F,(a,w,K,v))) for n,a,w,K,v in types]
    A=sum(n/(a*w) for n,a,w,K,v in T)
    V=sum(n*v for n,a,w,K,v in T)
    assert Q>0 and M>0 and R>1 and 0<=V<=Q
    assert all(n>0 and min(a,w)>0 and min(K,v)>=0 for n,a,w,K,v in T)
    L=min(-K*v for n,a,w,K,v in T)
    U=max(w*M+(w+K)*Q for n,a,w,K,v in T)
    def patterns(n):
        for i in range(2):
            for h in range(n-i+1):
                for cap in range(n-i-h+1):
                    yield n-i-h-cap,cap,h,i
    best=None
    for pat in product(*(patterns(row[0]) for row in T)):
        I=sum(t[-1] for t in pat)
        if I>1: continue
        B=A+sum((o+c+i)/w for (o,c,h,i),(_,a,w,K,v) in zip(pat,T))
        D=Q+sum(c*M for o,c,h,i in pat)
        lo,hi=D/B,(D+I*M)/B
        for (o,c,h,i),(_,a,w,K,v) in zip(pat,T):
            if c: lo=max(lo,w*M)
            if h: hi=min(hi,w*M)
            if i:
                # Bp-D <= p/w
                hi=min(hi,D/(B-1/w))
        if hi<lo: continue
        cells=[list(dict.fromkeys([(lo,L),(hi,L),(hi,U),(lo,U)]))]
        def split(g):
            out=[]
            for P in cells:
                vals=[g(p,l) for p,l in P]
                if min(vals)<0<max(vals):
                    out.extend([clip(P,g),clip(P,lambda p,l:-g(p,l))])
                else: out.append(P)
            cells[:]=out
        for (o,c,h,i),(_,a,w,K,v) in zip(pat,T):
            if o: split(lambda p,l:l+K*v)
            if c: split(lambda p,l:l+K*v-w*M)
            if i: split(lambda p,l:l+K*v-w*(B*p-D))
            if h:
                J=w+(R-1)*(w+K)
                split(lambda p,l:l+K*v-J*p/w)
                split(lambda p,l:l+K*v-J*M)
                split(lambda p,l:l+K*v-p)
        def shocks(p,l):
            for (o,c,h,i),(_,a,w,K,v) in zip(pat,T):
                J=w+(R-1)*(w+K)
                z=min(M,max(p/w,(l+K*v)/J))
                for count,d in [(o,F(0)),(c,M),(h,z),(i,B*p-D)]:
                    if count: yield count,w,K,v,d
        def value(p,l):
            ans=(Q-V)**2/A+2*l*V-R*A*p*p
            for n,w,K,v,d in shocks(p,l):
                ans+=n*(w*d*d+K*v*v-max(0,l+K*v-w*d)**2/(w+K)-R*w*max(d,p/w)**2)
            return ans
        for P in cells:
            # Fit the cell polynomial inside its own affine branch.
            p0=sum(p for p,l in P)/len(P)
            l0=sum(l for p,l in P)/len(P)
            def polynomial(p,l):
                ans=(Q-V)**2/A+2*l*V-R*A*p*p
                for (o,c,h,i),(_,a,w,K,v) in zip(pat,T):
                    J=w+(R-1)*(w+K)
                    q=(l0+K*v)/J
                    z=p/w if q<=p0/w else M if q>=M else (l+K*v)/J
                    for n,d,d0,off in [(o,F(0),F(0),p/w),(c,M,M,p/w),
                      (h,z,min(M,max(p0/w,q)),z),(i,B*p-D,B*p0-D,p/w)]:
                        if n:
                            H=(l+K*v-w*d)**2 if l0+K*v>=w*d0 else 0
                            ans+=n*(w*d*d+K*v*v-H/(w+K)-R*w*off**2)
                return ans
            val,(p,l)=maximize(P,polynomial)
            assert val==value(p,l)
            if best is None or val>best[0]: best=val,p,l,list(shocks(p,l))
    val,p,l,G=best
    assert A*p+sum(n*max(0,p/w-d) for n,w,K,v,d in G)==Q
    assert sum(n*max(0,l+K*v-w*d)/(w+K) for n,w,K,v,d in G)==V
    primal=(Q-V)**2/A-R*A*p*p
    for n,w,K,v,d in G:
        r=max(0,l+K*v-w*d)/(w+K)
        primal+=n*(w*(r+d)**2+K*(r-v)**2-R*w*max(p/w,d)**2)
    assert primal==val
    return val,[str(d) for n,w,K,v,d in G for _ in range(n)]

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Enable assertions")
    from oracle import separate as sym
    for a,b,eff,M,y,R in [(F(1,4),F(1,2),F(1,3),1,F(103,1000),F(11153,10000)),
                            (3,6,4,4,F(7,10),F(57,50))]:
        for k in [0,20]:
            ans=separate([(2,a,1,k,y),(2,b,1,k,y)],4,M,R)
            assert ans[0]==sym(4,eff,4,M,k,y,R)[0]
            print(a,b,k,ans)
            if not k or M==1: assert ans[0]<=0
    print("different weights",separate([(2,F(1,10),1,100,F(3,20)),(2,F(1,10),2,200,F(1,5))],4,1,F(5,4)))
    # Matched aggregate, two distinct weights, same plateau (weighted movement).
    W=[F(20,21),F(20,19)]
    for k in [0,20]:
        ans=separate([(2,F(1,3),w,k*w,F(103,1000)/w) for w in W],4,1,F(11153,10000))
        assert ans[0]==-F(13,250000)
    # Strict failure of a common high level at a trial plan.
    ans=separate([(2,F(1,10),1,100,F(3,20)),(2,F(1,10),2,200,F(1,5))],4,1,F(5,4))
    assert ans==(F(44819,63000),['194/315']*2+['247/315']*2)
    # Locked envelope at p0 bounds every scenario with some low coordinate.
    p0=F(4,30)
    R=F(5,4)
    T=[(1,F(3,20)),(2,F(1,5))]
    ceiling=(4-sum(2*v for w,v in T))**2/30-R*16/30+sum(2*w*v*v*R/(R-1) for w,v in T)
    for w,v in T:
        assert ceiling-(R-1)*w*(v/(R-1)-p0/w)**2+R*p0*p0/w < ans[0]
    # One-hit lower bound under hard locking, A=1/4.
    y=F(3,5)
    assert (4*(1-y)**2+y*y+2*y+4)/5==F(31,25)
    # Monotone root bracketing for the exact plateau.
    def delta(y): return (1-4*y)**2/3
    lo,hi=F(10327760863,10**11),F(10327760865,10**11)
    assert 12*lo**2 < delta(lo)*(1+delta(lo))
    assert 12*hi**2 > delta(hi)*(1+delta(hi))
    assert 25 < 3/delta(lo)-1 < 3/delta(hi)-1 < 26
    assert hi/delta(hi)<min(W) and max(W)<3*lo/delta(lo)
    print("PASS weighted controls, common-high exclusion, locked lower bound, plateau isolation")

