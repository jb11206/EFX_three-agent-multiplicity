"""Build the proof's complete local source import graph. Only prebuilt Lean + pinned Mathlib are used.
python3 verify.py --lean /path/to/lean --mathlib /path/to/mathlib4 --out /empty/new/output
Pass --check-only to validate the entire source manifest without compiling.
"""
from pathlib import Path
import argparse, hashlib, json, os, shutil, subprocess as sp, time
here=Path(__file__).resolve().parent
def H(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def ck(x,msg):
 if not x:raise SystemExit(msg)
a=argparse.ArgumentParser(description=__doc__);a.add_argument('--lean',required=True,type=Path);a.add_argument('--mathlib',required=True,type=Path);a.add_argument('--out',required=True,type=Path);a.add_argument('--check-only',action='store_true');args=a.parse_args()
m=json.loads((here/'manifest.json').read_text());lean=args.lean.resolve();mat=args.mathlib.resolve();out=args.out.resolve()
ck(not out.exists(),'new output directory required');ck((mat/'lake-manifest.json').is_file(),'Mathlib package lock missing')
ck(sp.check_output([lean,'--githash'],text=True).strip()==m['leanCommit'],'wrong Lean version/commit')
ck(sp.check_output(['git','-C',mat,'rev-parse','HEAD'],text=True).strip()==m['mathlibCommit'],'wrong mathlib commit')
ck(H(mat/'lake-manifest.json')==m['mathlibPackageLock'],'wrong Mathlib package lock')
ck(not sp.check_output(['git','-C',mat,'status','--porcelain','--untracked-files=no']),'modified tracked Mathlib sources')
mathpaths=[mat/'.lake/build/lib/lean']+sorted([p/'.lake/build/lib/lean' for p in (mat/'.lake/packages').iterdir() if (p/'.lake/build/lib/lean').is_dir()])
lib=Path(sp.check_output([lean,'--print-libdir'],text=True).strip()).resolve()
ck(lib.is_dir() and mathpaths[0].is_dir(),'built Lean and Mathlib distributions required')
src=here/'src'; order=m['order']; graph=m['project']
ck(set(order)==set(graph) and len(order)==len(graph),'bad order')
actual={str(p.relative_to(src)) for p in src.rglob('*.lean')}; want={str(Path(*n.split('.')).with_suffix('.lean')) for n in order}
ck(actual==want,'unexpected or absent source')
done=set()
for n in order:
 p=src/Path(*n.split('.')).with_suffix('.lean');ck(H(p)==graph[n]['sha256'],'source digest mismatch '+n)
 ck(all(j not in graph or j in done for j in graph[n]['imports']),'not topological '+n);done.add(n)
print('Source manifest checked:',len(order),'files',flush=True)
if args.check_only:quit()
obj=out/'objects';log=out/'logs';obj.mkdir(parents=True);log.mkdir()
env=dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[obj]+mathpaths))); R=[]
for ix,n in enumerate(order,1):
 f=Path(*n.split('.')).with_suffix('.lean');o=obj/f.with_suffix('.olean');o.parent.mkdir(parents=True,exist_ok=True)
 print(f'{ix}/{len(order)} {n}',flush=True)
 deps=sp.run([lean,'--deps',f],cwd=src,env=env,text=True,capture_output=True);ck(deps.returncode==0,'bad imported object '+n+' '+deps.stdout+deps.stderr)
 paths=sorted(set(Path(x).resolve() for x in deps.stdout.splitlines() if x));expected={(obj/Path(*y.split('.')).with_suffix('.olean')).resolve() for y in graph[n]['imports'] if y in graph}
 ck(expected=={p for p in paths if p.is_relative_to(obj)},'project object import mismatch '+n)
 ck(all(p.is_file() and (p.is_relative_to(obj) or p.is_relative_to(lib) or any(p.is_relative_to(d) for d in mathpaths)) for p in paths),'alien imported object '+n)
 l=log/(n+'.log')
 with l.open('wb') as f2:q=sp.run([lean,'-j1','--trust=0','-o',o,f],cwd=src,env=env,stdout=f2,stderr=sp.STDOUT)
 tx=l.read_text(); ck(q.returncode==0,'Lean failed '+n+' '+tx[-3000:])
 ck('declaration uses `sorry' not in tx and 'sorryAx' not in tx,'admission '+n)
 if n==m['target']:
  for t in m['theorems']:ck(f"'{t}' depends on axioms: [propext, Classical.choice, Quot.sound]" in tx,'missing expected axiom list '+t)
 R.append({'name':n,'objectSha256':H(o),'logSha256':H(l)});(out/'receipt.json').write_text(json.dumps(R,indent=1)+'\n')
print('PASS',len(R),'ordinary local project modules; final object',R[-1]['objectSha256'],flush=True)
