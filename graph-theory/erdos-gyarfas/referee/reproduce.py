"""Author's programs in separate processes. No imports of package code."""
from pathlib import Path
import hashlib, subprocess, sys, tempfile
wd=Path(__file__).resolve().parent
src=wd.parent/'computation'
if not __debug__:
    raise RuntimeError('Use Python with assertions enabled.')
def sha(b): return hashlib.sha256(b).hexdigest()
def call(*args):
    print('python -B',*args,flush=True)
    out=subprocess.run([sys.executable,'-B',*args],cwd=src,check=True,capture_output=True)
    if out.stderr: print(out.stderr.decode('utf8').strip())
    return out.stdout.decode('utf8').splitlines()
for k in (3,4):
    edges=call(f'sharp{k}.py')
    assert edges==(src/f'sharp{k}.edges').read_text().splitlines()
    print('regenerated edge list identical (line endings ignored)')
    if k==4 and '--skip4' in sys.argv: continue
    with tempfile.TemporaryDirectory() as scratch:
        p=Path(scratch)/'new.json'
        print(*call('closure.py',str(k),'--dump',str(p)),sep='\n')
        assert p.read_bytes()==(src/f'types{k}.json').read_bytes()
        print('regenerated JSON byte-identical',sha(p.read_bytes()))
for py in ['audit','abelian_check','expansion_check','replay']:
    print(*call(py+'.py'),sep='\n',flush=True)
