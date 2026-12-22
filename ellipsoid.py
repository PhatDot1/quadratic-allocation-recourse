"""Rational central cuts and minimax policy search. All arithmetic is exact.
The unit-simplex variables are late volumes divided by Q. Early volumes are
recovered by inverse-price allocation. Finite K only. Python 3.11+.
"""
from fractions import Fraction as F
from math import isqrt, lcm
from approx import local

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def bits(x):
    return max(x.numerator.bit_length(),x.denominator.bit_length())

def invroot(s,d):
    """Dyadic u with 1-d <= u*sqrt(s) <= 1."""
    k=max(0,(s.numerator.bit_length()-s.denominator.bit_length()+2)//2)+d.denominator.bit_length()
    u=F(isqrt((s.denominator<<(2*k))//s.numerator),1<<k)
    assert (1-d)**2<=u*u*s<=1
    return u

def update(c,A,g,i):
    n=len(c)
    assert n>=2 and any(g)
    d=F(1,64*n*n)
    v=[dot(row,g) for row in A]
    s=dot(v,g)
    u=invroot(s,d)
    # lambda_min of the next ideal shape is at least 4^(-i-1).
    D=1<<(2*(i+1)+(2*n*d.denominator).bit_length())
    def down(x):
        return F((x*D)//1,D)
    y=[down(x-u*z/(n+1)) for x,z in zip(c,v)]
    scale=(1+2*d)**2*F(n*n,n*n-1)
    B=[[down(scale*(A[j][k]-2*v[j]*v[k]/((n+1)*s)))+
        (F(n,D) if j==k else 0) for k in range(n)] for j in range(n)]
    return y,B

def rounds(n,r):
    assert 0<r<1
    b=(r.denominator//r.numerator).bit_length()
    return b+1 if n==1 else 4*n*n*b+1

def search(n,r,query,initial=None,limit=None):
    """query returns None on acceptance, otherwise a central cut normal.
    Returns (point or None, stats). None excludes a radius-r ball only.
    A user limit raises TimeoutError. It never certifies failure.
    """
    cap=rounds(n,r)
    stats=dict(steps=0,limit=cap,peak_bits=0,simplex=0,queries=0)
    c=[F(1,2*n)]*n
    A=[[F(j==k) for k in range(n)] for j in range(n)]
    if initial is not None:
        stats['queries']+=1
        if query(initial) is None: return initial,stats
    for i in range(cap):
        if limit is not None and i>=limit: raise TimeoutError("uncertified trial")
        stats['steps']+=1
        stats['peak_bits']=max(stats['peak_bits'],*(bits(x) for x in c),
                              *(bits(x) for row in A for x in row))
        if min(c)<0:
            g=[F(0)]*n
            g[c.index(min(c))]=F(-1)
            stats['simplex']+=1
        elif sum(c)>1:
            g=[F(1)]*n
            stats['simplex']+=1
        else:
            stats['queries']+=1
            g=query(c)
            if g is None: return c,stats
            if not any(g): return None,stats
        if n==1:
            radius=A[0][0]/2
            c=[c[0]+(-radius if g[0]>0 else radius)]
            A=[[radius]]
        else:
            c,A=update(c,A,g,i)
    return None,stats

def table(w,k,v,l,step,M,R,N):
    """Exact common-denominator table. Three quadratic pieces sampled by
    their coefficients at 0,1,2. Never evaluate an unclipped optimum as feasible."""
    t=l+k*v
    b=R*(w+k)*step
    den=w+(R-1)*(w+k)
    def poly(j,reg):
        x=j*step
        d=(M if reg==0 else (t-b*j)/den if reg==1 else F(0))
        return w*d*d+k*v*v-max(F(0),t-w*d)**2/(w+k)-R*w*(x+d)**2
    # In the interior polynomial, t-w*d >= 0 for all j >= 0.
    polys=[]
    for reg in range(3):
        a,b1,c=(poly(j,reg) for j in range(3))
        q=(a+c-2*b1)/2
        polys.append((q,b1-a-q,a))
    D=lcm(*(x.denominator for p in polys for x in p))
    coeff=[tuple(int(x*D) for x in p) for p in polys]
    end=(t-M*den)//b
    start=t//b
    vals=[]
    for j in range(N+1):
        a,h,c=coeff[0 if j<=end else 1 if j<=start else 2]
        vals.append((a*j+h)*j+c)
    return vals,D

def decide(rows,M,R,eta,early_exit=True):
    """Equivalent to approx.oracle. Early exit returns any strictly positive path."""
    T=sum(v for w,a,k,u,v in rows)
    Q=T+sum(u for w,a,k,u,v in rows)
    E=sum(1/(w*a) for w,a,k,u,v in rows)
    L=Q*Q/(E+sum(1/w for w,a,k,u,v in rows))
    H=max(w*M+(w+k)*Q for w,a,k,u,v in rows)
    N=-(-(len(rows)+1)*eta.denominator//eta.numerator)
    step=Q/N
    early=sum(w*a*u*u for w,a,k,u,v in rows)
    best=None
    l=F(0)
    while l<=H:
        tables=[table(w,k,v,l,step,M,R,N) for w,a,k,u,v in rows]
        last=R*step*step/E
        D=lcm(last.denominator,*(e for vals,e in tables))
        dp=None
        parents=[]
        for vals,e in tables:
            scaled=[x*(D//e) for x in vals]
            if dp is None:
                dp=scaled
                continue
            new=[]; parent=[]
            for j in range(N+1):
                score,p=max((dp[j-i]+scaled[i],i) for i in range(j+1))
                new.append(score); parent.append(p)
            dp=new
            parents.append(parent)
        charge=int(last*D)
        raw,j=max((v-charge*(N-j)**2,j) for j,v in enumerate(dp))
        val=early+2*l*T+F(raw,D)
        if best is None or val>best[0]:
            path=[]
            for parent in reversed(parents):
                path.append(parent[j])
                j-=path[-1]
            path.append(j)
            best=val,l,path[::-1]
            if val>0 and early_exit: break
        l=l*(1+eta) if l else eta*L/(2*Q)
    val,l,path=best
    check=early+2*l*T-last*(N-sum(path))**2
    cut=[]; demand=[]
    for j,(w,a,k,u,v) in zip(path,rows):
        g,z,r=local(w,k,v,l,j*step,M,R)
        check+=g
        demand.append(z)
        cut.append((2*w*a*u,2*l+2*k*(v-r)))
    assert check==val
    return val,demand,cut

def optimize(resources,Q,M,epsilon,limit=None):
    """Return a plan and lower/upper certificates for its minimax guarantee.
    resources = [(weight, relative early price, absolute switching price), ...].
    Pass integers, rational strings or Fractions. No floating-point tolerance.
    """
    resources=[tuple(map(F,row)) for row in resources]
    n=len(resources)
    Q,M,epsilon=map(F,(Q,M,epsilon))
    if not (n and Q>0 and M>0 and 0<epsilon<=1 and
            all(w>0 and a>0 and k>=0 for w,a,k in resources)):
        raise ValueError("invalid instance")
    e=epsilon/10
    b=1+e
    E=sum(1/(w*a) for w,a,k in resources)
    S=sum(1/w for w,a,k in resources)
    L=Q**2/(E+S)
    U=sum(w*(a*Q**2+(Q+M)**2) for w,a,k in resources)/L
    radius=e/(U*n*(n+1))
    def plan(c):
        return [(w,a,k,Q*(1-sum(c))/(E*w*a),Q*x) for (w,a,k),x in zip(resources,c)]
    def query(c):
        for normal,bound in reversed(cache):
            if dot(normal,c)>bound:
                return normal
        val,_,cut=decide(plan(c),M,R,e)
        if val<=0: return None
        normal=[Q*(v-u) for u,v in cut]
        cache.append((normal,dot(normal,c)-val))
        return normal
    seed=[1/(w*(E+S)) for w,a,k in resources]
    # Skip a redundant trial when the trivial lower bound already supplies slack.
    R=b*b
    history=[]
    while True:
        cache=[]
        point,stats=search(n,radius,query,seed,limit)
        stats['new_cuts']=len(cache)
        history.append((R,stats))
        if point is not None:
            lower=R/(b*b)
            upper=R*b*b/(1-e)
            assert lower<=upper<=(1+epsilon)*lower
            return plan(point),lower,upper,history
        if R>=b*U: raise ArithmeticError("inner ball lost")
        R*=b

