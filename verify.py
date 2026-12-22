"""Audit the release using the preinstalled compiler and cached mathlib."""
import argparse,os,re,sys,subprocess
from pathlib import Path
root=Path(__file__).resolve().parent
def run(args):
    print("Checking",args[-1],flush=True)
    p=subprocess.run(args,cwd=root,encoding='utf8',capture_output=True,timeout=600)
    if p.returncode:
        print(p.stdout,p.stderr)
        raise SystemExit(p.returncode)
    return p.stdout

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--only',choices=['lean','python'])
    mode=parser.parse_args().only
    if mode!='python':
        lean=os.environ.get('LEAN','lean')
        version=run([lean,'--version'])
        assert 'version 4.36.0' in version,version
        for name,n in [('Structure',9),('Hardness',18),('Theorem5',31)]:
            file='lean/'+name+'.lean'
            assert not re.search(r'\b(sorry|axiom|admit|unsafe)\b',(root/file).read_text(encoding="utf-8-sig"))
            log=run([lean,'-j2',file])
            reports=re.findall(r"depends on axioms: \[(.*?)\]",log)
            assert len(reports)==n and not ('warning:' in log or 'error:' in log),log
            assert all(set(s.split(', '))=={'propext','Quot.sound','Classical.choice'} for s in reports)
            print(n,'standard-only axiom reports',flush=True)
    if mode!='lean':
        for name in ['separate','curve','hardness_check','approx','review_regression','test_ellipsoid','check_results']:
            print(run([sys.executable,'-B',name+'.py']).strip().splitlines()[-1],flush=True)
    print("PASS")
if __name__=='__main__':
    if not __debug__: raise RuntimeError("Enable assertions")
    main()
