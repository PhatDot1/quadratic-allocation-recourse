"""Exact regressions on rounding and scaling, plus the two-resource benchmark."""
from fractions import Fraction as F
from math import ceil
from ellipsoid import decide, optimize
from oracle import separate

def test_ticks(w,a,d,eta):
    # Independent offline inversion, Q=1
    E=sum(1/(u*v) for u,v in zip(w,a))
    p=min((1+sum(d[i] for i in S))/(E+sum(1/w[i] for i in S))
          for mask in range(1<<len(w)) for S in [[i for i in range(len(w)) if mask>>i&1]])
    x=[E*p]+[max(0,p/u-v) for u,v in zip(w,d)]
    assert sum(x)==1
    N=ceil(len(x)/eta)
    j=[int(s*N*(1+eta)) for s in x]
    left=sum(j)-N
    assert left>=0
    for i in range(len(j)):
        drop=min(j[i],left)
        j[i]-=drop
        left-=drop
    y=[F(t,N) for t in j]
    def cost(z):return z[0]**2/E+sum(u*(s+t)**2 for u,s,t in zip(w,z[1:],d))
    assert sum(y)==1 and all(0<=v<=(1+eta)*u for u,v in zip(x,y))
    assert cost(x)<=cost(y)<=(1+eta)**2*cost(x)
    print("ticks",N,"optimal",x,"rounded",y,"factor",float(cost(y)/cost(x)))

def benchmark():
    # For symmetric plans the exact oracle returns an adverse demand.
    # A supporting line of that branch excludes an interval of first plans.
    L,U=F(11,10),F(9,8)
    y0=F(1,10)
    def trial(y,R):
        val,G=separate(2,F(1,3),2,1,99,y,R)
        l=min((200*y+sum(c*d for c,d in G[:j]))/sum(c for c,d in G[:j])
              for j in range(1,len(G)+1))
        return val,4*(l-99*y-(1-y)/3)
    assert trial(y0,U)[0]<=0
    for _ in range(21):
        R=(L+U)/2
        l,h=F(0),F(1)
        for _ in range(100):
            y=((l+h)/2).limit_denominator(10**10)
            v,s=trial(y,R)
            if v<=0:
                U,y0=R,y
                break
            if s>0:h=min(h,y-v/s)
            if s<0:l=max(l,y-v/s)
            if s==0 or l>h:
                L=R
                break
        else: raise ArithmeticError
    print("two-resource bracket",L,U,float(L),float(U))
    return L,U

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Enable assertions")
    test_ticks([F(1)]*4,[F(10**6)]*4,[F(0)]*4,F(1,100))
    for shock in [F(0),F(1,10**7)]:
        test_ticks([F(10**8),F(1)],[F(1)]*2,[shock,F(0)],F(1,100))
    lo,hi=benchmark()
    assert lo<F(28,25)<hi
    assert separate(2,F(1,3),2,1,99,F(1,10),F(28,25))[0]==0
    # Lower witnesses are silence and a single 4/5 shock at the optimal plan.
    # G_0 = 4/3*(y-1/10)^2 - 2/5*(y-1/10).
    # At a single hit the slope is +2/5 at 1/10. Check the exact identity.
    assert F(7,25)-F(28,25)/F(7,2)+F(1,2)*F(1,100)/F(1,8)==0
    # Scaling the full cost function leaves signs for a fixed plan. Rounded centers need not coincide.
    for scale in [F(1),F(1,10**24)]:
        types=[(scale,F(1,3),99*scale)]*2
        plan,L,U,hist=optimize(types,2,1,F(1))
        assert L<=lo<=hi<=U
        val=decide(plan,F(1),hist[-1][0],F(1,10),False)[0]
        assert val<=0
        # Independently certify the achieved plan. Test both a positive
        # and a negative gap at the same fixed plan in both cost units.
        assert plan[0][3:]==plan[1][3:]
        assert separate(2,F(1,3),2,1,99,plan[0][4],U)[0]<=0
        fixed=[(*row,F(9,10),F(1,10)) for row in types]
        gaps=[decide(fixed,F(1),r,F(1,10),False)[0]/scale for r in [F(1),F(9,8)]]
        assert gaps[0]>0>gaps[1]
        if scale==1: ref=gaps
        else: assert gaps==ref
        print("scale",scale,"interval",L,U,"gap sign",val<=0)
    print("PASS")

