"""Check the frozen benchmark certificates and generate the article table."""
from benchmark import F,BOOKS,base,CASES
from separate import separate
from collections import Counter
import json,sys,statistics
from pathlib import Path
def main():
    result=json.loads(Path('experiments/results.json').read_text())
    assert len(result['policies'])==len(CASES)
    assert len(result['timings'])==12
    lines=[]
    for rec in result['timings']:
        assert 0<rec['seconds']==statistics.median(rec['times'])
    for row,(name,eps) in zip(result['policies'],CASES):
        assert (name,eps)==(row['case'],row['eps'])
        types=[tuple(map(F,a)) for a in BOOKS[name]]
        late=list(map(F,row['late']))
        assert len(late)==len(types) and min(late)>=0 and sum(late)<=1
        for label,plan in [('myopic',[r[-1] for r in base(types)]),('plan',late)]:
            count=Counter((a,w,k,v) for (w,a,k),v in zip(types,plan))
            t=[(n,*r) for r,n in count.items()]
            lo,hi=F(row[label+'_lo']),F(row[label+'_hi'])
            assert 1<lo<hi and hi-lo<=F(1,16384)
            assert separate(t,1,1,lo)[0]>0 and separate(t,1,1,hi)[0]<=0
        L,U=F(row['lower']),F(row['upper'])
        assert L<=hi and lo<=U and U<=(1+F(eps))*L
        assert hi<F(row['myopic_lo'])
        def mid(k):return float((F(row[k+'_lo'])+F(row[k+'_hi']))/2)
        lines.append(f"{name.capitalize()} & {float(F(eps)):.2f} & {row['seconds']:.2f} & {row['steps']} & {row['cuts']} & {mid('myopic'):.4f} & {mid('plan'):.4f} & {float(L):.3f} & {float(U):.3f} "+r'\\')
    path=Path('paper/policies.tex')
    output='\n'.join(lines)+'\n'
    if '--write' in sys.argv:path.write_text(output,encoding='ascii')
    assert path.read_text()==output
    print('PASS 18 independent ratio brackets and 12 timing medians')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    main()
