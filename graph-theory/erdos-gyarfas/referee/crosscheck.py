"""Independent reconstruction of the C32-only samples in the C++ logs."""
from pathlib import Path
from collections import Counter
import json,re
root=Path(__file__).resolve().parent
types=json.loads((root.parent/'computation'/'types4.json').read_bytes())
assert __debug__
for b in (3,4):
    subset=[(r['n']-b,i) for i,r in enumerate(types) if r['b']==b]
    n=max(subset)[0];print('b',b,'count',len(subset),'max interior',n,'indices',[i for s,i in subset if s==n])
def build(placements):
    g=[set() for _ in range(5)]
    for i,v in placements:
        r=types[i]
        assert r['b']==len(v)==len(set(v)) and 0 in v
        ids=v+list(range(len(g),len(g)+r['n']-r['b']))
        g.extend(set() for _ in range(r['n']-r['b']))
        for x,y in r['edges']:
            a,b=ids[x],ids[y]
            assert a!=b and b not in g[a]
            g[a].add(b);g[b].add(a)
    return g
def short(g):
    # Exhaust all simple paths to length 15, no minimum-root optimisation.
    c=Counter()
    for s in range(len(g)):
        q=[(s,{s})]
        while q:
            u,vis=q.pop()
            if s in g[u] and len(vis) in (4,8,16):c[len(vis)]+=1
            if len(vis)<16:q.extend((v,vis|{v}) for v in g[u]-vis)
    return c
for mode in ['max','min','all']:
    report=(root/f'replay4-{mode}.txt').read_text()
    assert report.endswith("CLOSED\n")
    line=next(s for s in report.splitlines() if s.startswith("C32-only"))
    assert "mask=0 " in line
    placements=[(int(i),list(map(int,p))) for i,p in re.findall(r'(\d+)@(\d+)',line)]
    g=build(placements)
    assert short(g)=={}
    path=list(map(int,line.split(' cycle ')[1].split()))
    assert len(path)==len(set(path))==32 and all(y in g[x] for x,y in zip(path,path[1:]+path[:1]))
    print(mode,placements,'n',len(g),'C4,C8,C16 absent; C32 valid')

# Synthetic test for the logic of the path filter. Each x-y path passes through
# z. A false C16 could arise from adding 5 and 11 if z were ignored.
# These are deliberately just paths, not entries of the retained table.
g=[set() for _ in range(3)]
for l,r in [(2,3),(3,8)]:
    for a,b,d in [(0,2,l),(2,1,r)]:
        p=[a]+list(range(len(g),len(g)+d-1))+[b]
        g.extend(set() for _ in range(d-1))
        for u,v in zip(p,p[1:]):g[u].add(v);g[v].add(u)
assert not short(g) and len(g)==15
print('synthetic intersecting paths: 5+11=16, no C16 (only 15 vertices)')
