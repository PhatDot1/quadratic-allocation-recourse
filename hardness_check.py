"""Strict violation vs PARTITION. Standard library only."""
from fractions import Fraction as F
from itertools import product,combinations_with_replacement
from separate import separate

def c(r): return (F(306,1000)-F(27,100)*r)*625/9
a=F(9,1250)
def h(r): return (F(28,25)-r)*(r-F(99,100))+a*c(r)**2
def encode(items):
    B=sum(items)
    lo,hi=F(1122,1000),F(1123,1000)
    assert h(lo)>0>=h(hi)
    while hi-lo>=a/(400*B**2):
        m=(hi+lo)/2
        if h(m)>0: lo=m
        else: hi=m
    assert 0<h(lo)<a/(400*B**2)
    s=[F(i,10*B) for i in items]+[c(lo)-F(1,20),F(19,20)-c(lo)]
    assert sum(s)==1 and min(s)>0
    return lo,s

def gap(r,f): return F(7,25)-r/(4-f)+f/(100*r-99-f)

def check(items,full=False):
    r,s=encode(items)
    B=sum(items)
    yes=False
    for hit in product([0,1],repeat=len(s)):
        f=sum(q*b for q,b in zip(s,hit))
        g=gap(r,f)
        expect=hit[-2:]==(1,0) and 2*sum(i*b for i,b in zip(items,hit))==B
        assert (g>0)==expect
        assert (4-f)*(r-F(99,100)-f/100)*g==h(r)-a*(f-c(r))**2
        yes|=expect
    if full:
        rows=[(1,F(1,3),1/q,99/q,q/10) for q in s]
        actual=separate(rows,1,1,r)[0]
        expected=max(gap(r,sum(q*b for q,b in zip(s,hit))) for hit in product([0,1],repeat=len(s)))
        assert actual==expected
        print(items,yes,"independent planar check OK")
if __name__=="__main__":
    if not __debug__: raise RuntimeError("Enable assertions")
    for x in [(1,1),(1,2),(1,2,3),(2,2,2)]: check(x,True)
    cases=[x for n in range(1,6) for x in combinations_with_replacement(range(1,6),n)]
    for x in cases: check(x)
    check((2**100,2**100-1,1))
    print(len(cases),"small multisets plus 101-bit case PASS")

