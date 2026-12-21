"""Run the two immutable original independent checkers from a read-only ZIP.
No witness extraction, rewrite, Lean, or network. Python assertions required.
"""
import hashlib, importlib.util, importlib.machinery, json, sys, zipfile
from pathlib import Path
from fractions import Fraction
A=Path(sys.argv[1])
B=Path('/__f032_s1_archive_readonly__')
PREFIX='chen-numerical-evidence-20261010-renewal-v2/goldbach-research/'
PIN={
 'eighth-radial-independent-20261009':('34f87ef7c4aa5ba3e9e30491bc55b17d26929d6b','5fef334f2bc4a2f5a361d5b9eb57e6474c2d889b5d5b5b082bbac5e911be99ff'),
 'eighth-prefix-family-independent-20261009':('b5a4e188547835a6ffd7bab3f4d1649169058ec4','8c77f5ddd868fa74183bdd27b71da534dbd143c3f78aa75270e84eb92c307aeb')}
MISSING={
 'eighth-prefix-factor-interface-independent-20261009.json':'2e7532796c08b32fe264658af24b385a88798dec81b8c9aad229c45c315ca2be',
 'eighth-radial-reduction-20261009-finalize.py':'0e558601bccb275c39ee8dab029e641dc1650b792045a8461cea73c0d8f11218',
 'eighth-prefix-family-20261009-navigation.py':'572f9a5ad03d9aed65078966ddf0b92039a156476a427d5fcd54766936a9f86e',
 'eighth-prefix-family-20261009-exact.py':'e9a38f9f370bccc69613ccbe1da7a81114891e7965a138ec9ebe33f07e55818a',
 'eighth-prefix-method-pilot-20261009-cell-navigation.py':'5d561431ecc5e359d198555017f7df8bd9fc26f446312a8fc3865c2319f00b6e',
 'eighth-prefix-method-pilot-20261009.py':'f5598e6239c92fce54e0e5d5837a14914e83d4e5da56cf10655081b4dcd5eb96',
 'eighth-prefix-method-pilot-20261009-navigation.json':'a67546903d250a20e783bd498f2a229cb43a15edc7ca5aa19971404dfb8085bf',
}
READBYTES=Path.read_bytes
READTEXT=Path.read_text
WRITEBYTES=Path.write_bytes
WRITETEXT=Path.write_text
SPEC=importlib.util.spec_from_file_location
def digest(b):return hashlib.sha256(b).hexdigest()
def run(stem):
 assert __debug__
 with zipfile.ZipFile(A) as z:
  local={n[len(PREFIX):] for n in z.namelist() if n.startswith(PREFIX)}
  assert len(local)==sum(n.startswith(PREFIX) for n in z.namelist())
  def raw(n):
   assert isinstance(n,str) and n in local and Path(n).name==n
   inf=z.getinfo(PREFIX+n)
   assert not inf.is_dir() and 0<inf.file_size<100_000_000, (n,inf.file_size)
   return z.read(inf)
  rpt=raw(stem+'.json')
  assert hashlib.sha1(f'blob {len(rpt)}\0'.encode()+rpt).hexdigest()==PIN[stem][0] and digest(rpt)==PIN[stem][1]
  fixed=json.loads(rpt);pins=fixed['bindings_sha256']
  assert pins and all(digest(raw(n))==h for n,h in pins.items())
  print(json.dumps(dict(phase='INPUT_BOUND',report=stem,report_sha256=digest(rpt),script_sha256=pins[stem+'.py'],files=len(pins))),flush=True)
  def bb(self):
   return raw(self.name) if self.parent==B else READBYTES(self)
  def tt(self,encoding=None,errors=None,newline=None):
   if self.parent==B:
    s=raw(self.name).decode(encoding or 'utf-8',errors=errors or 'strict')
    return s.replace('\r\n','\n').replace('\r','\n') if newline is None else s
   return READTEXT(self,encoding=encoding,errors=errors)
  def no_write(self,*args,**kwargs):raise RuntimeError('READONLY_TRAINING_REPLAY')
  allowed={n for n in pins if n.endswith('.py')}
  class Loader:
   def __init__(self,n):self.n=n
   def create_module(self,spec):return None
   def exec_module(self,module):
    assert self.n in allowed
    module.__file__=str(B/self.n)
    bb_=raw(self.n)
    assert digest(bb_)==pins[self.n]
    exec(compile(bb_,module.__file__,'exec'),module.__dict__)
  def spec(name,location=None,*,loader=None,submodule_search_locations=None):
   if location is not None and Path(location).parent==B:
    n=Path(location).name
    return importlib.machinery.ModuleSpec(name,Loader(n),origin=str(B/n))
   return SPEC(name,location,loader=loader,submodule_search_locations=submodule_search_locations)
  sys.argv=[str(B/(stem+'.py')),'--verify']
  Path.read_bytes=bb;Path.read_text=tt;Path.write_bytes=no_write;Path.write_text=no_write
  importlib.util.spec_from_file_location=spec
  try:
   src=raw(stem+'.py')
   assert digest(src)==pins[stem+'.py']
   omissions=set()
   seen=0
   def audit_historical(name,expected):
    nonlocal seen
    if name in local:
     assert digest(raw(name))==expected,(name,expected)
     seen+=1
    else:
     assert MISSING.get(name)==expected,(name,expected)
     if name not in omissions:
      print(json.dumps(dict(phase='UNCHECKED_OLDER_PROVENANCE_ONLY',report=stem,old_file=name,old_declared_sha256=expected)),flush=True)
     omissions.add(name)
   if stem.startswith('eighth-radial'):
    old=b"for p,h in read(n).get('bindings_sha256',{}).items():assert sha(p)==h,(n,p)"
    new=b"for p,h in read(n).get('bindings_sha256',{}).items():audit_historical(p,h)"
   else:
    old=b"for n,h in d['bindings_sha256'].items():assert sha(n)==h,n"
    new=b"for n,h in d['bindings_sha256'].items():audit_historical(n,h)"
   assert src.count(old)==1
   scoped=src.replace(old,new)
   print(json.dumps(dict(phase='PROOF_ONLY_TRANSPARENT_REPLAY',report=stem,scoped_script_sha256=digest(scoped),only_edit='scope the historical provenance check; numerical tests and final exact saved result comparison unchanged')),flush=True)
   base={'__name__':'__main__','__file__':str(B/(stem+'.py')),'audit_historical':audit_historical}
   exec(compile(scoped,base['__file__'],'exec'),base)
   expected_missing=set(list(MISSING)[:2] if stem.startswith('eighth-radial') else list(MISSING)[2:])
   assert omissions==expected_missing,(omissions,expected_missing)
   print(json.dumps(dict(phase='HISTORICAL_PROVENANCE_SUMMARY',report=stem,present_hash_checks=seen,missing_old_only=len(omissions))),flush=True)
  finally:
   Path.read_bytes=READBYTES;Path.read_text=READTEXT;Path.write_bytes=WRITEBYTES;Path.write_text=WRITETEXT
   importlib.util.spec_from_file_location=SPEC
  gain=Fraction(fixed.get('whole_cell_max') or fixed['new_gain_lower'])
  q=gain*2**96
  assert q.denominator==1
  print(json.dumps(dict(phase='ORIGINAL_VERIFY_ASSERTIONS_COMPLETE',report=stem,numeratorQ96=str(q),floor10p14=int(10**14*gain),counts=[fixed.get('outer_simplices'),fixed.get('checked_panel_floors'),fixed.get('checked_factor_first_moments'),fixed.get('new_cells'),fixed.get('adopted_cell_excluded'),fixed.get('simplices')])),flush=True)
if __name__=='__main__':
 import concurrent.futures as cf
 assert __debug__ and A.stat().st_size==323605374
 with A.open('rb') as f:print('ARCHIVE_SHA256',hashlib.file_digest(f,'sha256').hexdigest(),flush=True)
 with cf.ProcessPoolExecutor(max_workers=2) as pool:
  tasks={pool.submit(run,k):k for k in PIN}
  fails=[]
  for q in cf.as_completed(tasks):
   try:q.result()
   except Exception as err:
    import traceback
    traceback.print_exc();fails.append(tasks[q])
  assert not fails, fails
 print('F032_G15_G16_BOTH_PROOF_ONLY_EXACT_PYTHON_REPLAYS_COMPLETE historic_optional_source_chain_complete=false native_compiles=0',flush=True)
