"""Run from the repository root with Python 3.11+. No network or third party packages."""
from fractions import Fraction as F
from collections import Counter
from pathlib import Path
import json, sys, time, subprocess, platform, statistics
from ellipsoid import optimize, decide
from separate import separate

BOOKS={
 'single': [(1,1,0)],
 'pair': [(1,1,0),(2,2,3)],
 'free': [(1,F(1,3),0)]*2,
 'sticky': [(1,F(1,3),99)]*2,
 'wide': [(F(1,8),F(1,3),0),(8,2,64)],
 'three': [(1,1,2),(1,3,5),(2,1,0)],
 'four': [(1,F(1,3),99)]*4}
CASES=[('single','1/10'),('pair','1'),('pair','1/2'),('free','1/2'),
       ('sticky','1/2'),('wide','1'),('three','3/4'),('four','1'),('pair','1/4')]
def base(types):
    den=sum(1/(w*a)+1/w for w,a,k in types)
    return [(w,a,k,1/(den*w*a),1/(den*w)) for w,a,k in types]

def certify(rows):
    # The planar oracle assumes optimal early distribution. Verify that premise.
    assert sum(u+v for _,_,_,u,v in rows)==1 and min(min(u,v) for _,_,_,u,v in rows)>=0
    assert len({w*a*u for w,a,k,u,v in rows})==1
    counts=Counter((a,w,k,v) for w,a,k,u,v in rows)
    t=[(n,*row) for row,n in counts.items()]
    def gap(R): return separate(t,1,1,R)[0]
    lo,hi=F(1),F(2)
    while gap(hi)>0: lo,hi=hi,hi*2
    for _ in range(14):
        mid=(lo+hi)/2
        if gap(mid)>0: lo=mid
        else: hi=mid
    assert (lo==1 or gap(lo)>0) and gap(hi)<=0
    return lo,hi

def solve(k):
    key,eps=CASES[k]
    types=[tuple(map(F,row)) for row in BOOKS[key]]
    t=time.perf_counter()
    plan,L,U,H=optimize(types,1,1,F(eps))
    sec=time.perf_counter()-t
    assert U<=(1+F(eps))*L
    pl,pu=certify(plan)
    ml,mu=certify(base(types))
    assert L<=pu and pl<=U
    return dict(case=key,n=len(types),eps=eps,seconds=round(sec,6),late=[str(row[-1]) for row in plan],
                lower=str(L),upper=str(U),plan_lo=str(pl),plan_hi=str(pu),myopic_lo=str(ml),myopic_hi=str(mu),
                steps=sum(i['steps'] for _,i in H),cuts=sum(i['new_cuts'] for _,i in H),
                peak_bits=max(i['peak_bits'] for _,i in H),trials=len(H))
def speed():
    for n in (1,2,4,8):
        types=[tuple(map(F,BOOKS['pair'][i%2])) for i in range(n)]
        for eps in (F(1),F(1,2),F(1,4)):
            raw=[]
            for _ in range(3):
                t=time.perf_counter()
                out=decide(base(types),F(1),F(9,8),eps/10,early_exit=False)
                raw.append(round(time.perf_counter()-t,6))
            yield dict(n=n,eps=str(eps),seconds=statistics.median(raw),times=raw,gap=str(out[0]))
def run():
    path=Path(sys.argv[1] if len(sys.argv)>1 else 'experiments/replay.json')
    data=dict(python=platform.python_version(),system=platform.system(),machine=platform.machine(),
              timings=[],policies=[])
    if path.exists(): raise SystemExit('Choose a new results filename')
    def save(row,group):
        data[group].append(row)
        path.write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
        print(group,row.get('case',row['n']),row['eps'],row.get('seconds','timeout'),flush=True)
    for row in speed(): save(row,'timings')
    for i,(key,eps) in enumerate(CASES):
        try:
            p=subprocess.run([sys.executable,__file__,'--case',str(i)],capture_output=True,
                             text=True,timeout=180)
            if p.returncode: raise RuntimeError(p.stderr)
            row=json.loads(p.stdout)
        except subprocess.TimeoutExpired:
            row=dict(case=key,n=len(BOOKS[key]),eps=eps,timeout=180)
        save(row,'policies')
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    if sys.argv[1:2]==['--case']: print(json.dumps(solve(int(sys.argv[2]))))
    else: run()
