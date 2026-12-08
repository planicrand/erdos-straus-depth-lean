"""Compile the actual local import closure of V10ES in dependency order.
Run inside the pinned project's lake env. External imports must be built already.
"""
import pathlib,re,subprocess,sys
root=pathlib.Path(__file__).resolve().parent
seen=set(); stack=set(); order=[]
def visit(module):
    p=root/(module.replace('.','/')+'.lean')
    if not p.is_file() or module in seen:return
    if module in stack:raise RuntimeError('cyclic import: '+module)
    stack.add(module)
    for line in p.read_text().splitlines():
        m=re.match(r'^\s*(?:public\s+)?import\s+([\w.]+)',line)
        if m:visit(m[1])
    stack.remove(module); seen.add(module); order.append(p)
visit('V10Mod840')
if '--list' in sys.argv:
    print('\n'.join(str(p.relative_to(root)) for p in order));sys.exit(0)
for p in order:
    print('BUILD',p.relative_to(root),flush=True)
    subprocess.run(['lean','-j2','-o',str(p.with_suffix('.olean')),str(p)],cwd=root,check=True)
