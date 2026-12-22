"""Recreate TikZ plot coordinates from exact four-line tests."""
from fractions import Fraction as F
from pathlib import Path
from curve import gap
import math,sys

def evaluate(k):
    if k<=25.1294178: return 1.11481312067544
    c=F(1,k+1)
    lo,hi=F(11148131,10000000),F(9,8)
    for _ in range(19):
        R=(lo+hi)/2
        a,b=F(9,100),F(114,1000)
        for _ in range(90):
            y=((a+b)/2).limit_denominator(10**12)
            g,s,_=gap(y,R,c)
            if g<=0:
                hi=R
                break
            if s>0:b=min(b,y-g/s)
            if s<0:a=max(a,y-g/s)
            if s==0 or a>b:
                lo=R
                break
        else: raise ArithmeticError
    return float((lo+hi)/2)
ks=[0,25.1294178,*range(26,61,2),65,70,80,90,100,120,150,180,210,270,350,450,600,800,1000]
coords=['(%.5f,%.5f)'%(4*math.log10(k+1),360*(evaluate(k)-1.114)) for k in ks]
s='\\draw[very thick,tealblue] plot coordinates {'+' '.join(coords)+'};\n'
file=Path('paper/curvepoints.tex')
if '--write' in sys.argv:file.write_text(s,encoding='ascii')
assert file.read_text()==s
print('PASS',len(ks),'curve coordinates')

