"""Exact worst-case separation over [0,M]^n. Python standard library."""
from fractions import Fraction as F

def clip(poly,g):
    out=[]
    for A,B in zip(poly,poly[1:]+poly[:1]):
        s,t=g(*A),g(*B)
        if s>=0: out.append(A)
        if s*t<0: out.append(tuple(x+(y-x)*s/(s-t) for x,y in zip(A,B)))
    return list(dict.fromkeys(out))

def maximize(poly,f):
    # Recover coefficients by differences, inspect vertices, edges and interior.
    pts=poly[:]
    for A,B in zip(poly,poly[1:]+poly[:1]):
        def line(t): return tuple(x+t*(y-x) for x,y in zip(A,B))
        l,h,c=f(*A),f(*B),f(*line(F(1,2)))
        q=2*(l+h-2*c)
        if q<0:
            t=(q+l-h)/(2*q)
            if 0<t<1: pts.append(line(t))
    if len(poly)>=3:
        o=F(0)
        c=f(o,o)
        b=(f(o+1,o)-f(o-1,o))/2
        e=(f(o,o+1)-f(o,o-1))/2
        a=f(o+1,o)-b-c
        g=f(o,o+1)-e-c
        h=f(o+1,o+1)-a-b-c-e-g
        det=4*a*g-h*h
        if det>0 and a<0:
            x,z=(h*e-2*g*b)/det,(h*b-2*a*e)/det
            cross=[(v-u)*(z-w)-(s-w)*(x-u)
                   for (u,w),(v,s) in zip(poly,poly[1:]+poly[:1])]
            if min(cross)>=0 or max(cross)<=0: pts.append((x,z))
    return max((f(*P),P) for P in pts)

def separate(n,a,Q,M,k,y,R):
    a,Q,M,k,y,R=map(F,(a,Q,M,k,y,R))
    assert n>=2 and M>=a*Q/n and k>=0 and 0<=y<=Q/n and R>=1 and a>0 and Q>0
    best=None
    for m in range(n+1):
        lo=Q/(n/a+n-m)
        hi=Q/(n/a+max(0,n-m-1))
        poly=[(lo,lo),(hi,hi),(hi,M),(lo,M)]
        def groups(p,z):
            return [(c,d) for c,d in [(max(n-m-1,0),F(0)),(int(m<n),(n/a+n-m)*p-Q),(m,z)] if c]
        for j in range(1,len(groups(lo,M))+1):
            def level(p,z):
                G=groups(p,z)[:j]
                return ((1+k)*n*y+sum(c*d for c,d in G))/sum(c for c,d in G)
            P=clip(poly,lambda p,z:level(p,z)-groups(p,z)[j-1][1])
            if j<len(groups(lo,M)):
                P=clip(P,lambda p,z:groups(p,z)[j][1]-level(p,z))
            if not P: continue
            def gap(p,z):
                G=groups(p,z)
                l=level(p,z)
                return (n*a*(Q/n-y)**2-k*n*y*y+sum(c*d*d for c,d in G)
                        +(2*l*n*y-sum(c*(l-d)**2 for c,d in G[:j])/(1+k))
                        -R*((n/a+n-m)*p*p+m*z*z))
            val,(p,z)=maximize(P,gap)
            candidate=val,[(c,d) for c,d in groups(p,z)]
            if best is None or val>best[0]: best=candidate
    return best
