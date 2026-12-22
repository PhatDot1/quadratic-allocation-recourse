"""Exact interval certificates for the four-resource competitive curve."""
from fractions import Fraction as F
from oracle import separate
def gap(y,R,c):
    def at(f):
        z=y/(R-1+c*(1-f))
        assert F(1,3)<z<1
        g=(1-y)**2/3+y*y-R/(4-f)+f*y*z
        return g,-2*(1-y)/3+2*y+2*f*z,f
    return max(at(F(i,4)) for i in range(5))

def solve(k):
    c=F(1,k+1) if k is not None else F(0)
    L,U=F(11148131,10000000),F(9,8)
    w=F(1,10)
    assert gap(w,U,c)[0]<=0
    for _ in range(21):
        R=(L+U)/2
        l,h=F(9,100),F(114,1000)
        for _ in range(80):
            y=((l+h)/2).limit_denominator(10**12)
            g,s,f=gap(y,R,c)
            if g<=0:
                U,w=R,y
                break
            if s>0: h=min(h,y-g/s)
            if s<0: l=max(l,y-g/s)
            if s==0 or l>h:
                L=R
                break
        else: raise ArithmeticError("unresolved")
    if k is not None:
        for y in [w,F(9,100),F(114,1000)]:
            assert separate(4,F(1,3),4,1,k,y,U)[0]==4*gap(y,U,c)[0]
    print(k, float(L),float(U),w)
if __name__=="__main__":
    if not __debug__: raise RuntimeError("Enable assertions")
    for k in [26,30,50,500,None]: solve(k)

