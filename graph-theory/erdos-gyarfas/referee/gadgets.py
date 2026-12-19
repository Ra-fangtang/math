"""Compare each induced part with Garcia arXiv:2609.04686 section 3, Exoo H15."""
from pathlib import Path
from collections import Counter
root=Path(__file__).resolve().parent
assert __debug__
# H7 numbering u,v,w,a,b,c,d. H15 has z=14, terminals uA,uB,z.
seven=[(1,3),(3,4),(4,2),(5,1),(2,6),(3,5),(5,0),(0,6),(6,4)]
fifteen=seven+[(i+7,j+7) for i,j in seven]+[(1,8),(2,14),(14,9)]
def graph(n,edges):
    g=[set() for _ in range(n)]
    for x,y in edges:g[x].add(y);g[y].add(x)
    return g
h=graph(15,fifteen)
def embed(g,ports):
    def walk(m):
        if len(m)==15:
            assert all({m[v] for v in h[i]}==g[m[i]] for i in m)
            return [m[i] for i in range(15)]
        x=max(set(range(15))-m.keys(),key=lambda t:len(h[t]&m.keys()))
        for y in set.intersection(*(g[m[i]] for i in h[x]&m.keys()))-set(m.values()):
            if all((m[i] in g[y])==(i in h[x]) for i in m) and len(g[y])==len(h[x]):
                r=walk({**m,x:y})
                if r:return r
    return walk(dict(zip([0,7,14],ports)))
def check(k,n,ports):
    inv={u:i for i,p in enumerate(ports) for u in p}
    es=[tuple(map(int,s.split())) for s in (root.parent/'computation'/f'sharp{k}.edges').read_text().splitlines()]
    cuts=[(x,y) for x,y in es if x in inv and y in inv]
    g=graph(n,set(es)-set(cuts))
    maps=[embed(g,p) if len(p)==3 else list(p) for p in ports]
    assert sorted(x for p in maps for x in p)==list(range(n))
    assert all(not g[p[0]] for p in ports if len(p)==1)
    print(f'sharp{k} H15 maps (positions 0,7,14 are the ports) and singletons')
    print(*maps,sep='\n')
    parts=Counter(tuple(sorted((inv[x],inv[y]))) for x,y in cuts)
    print('quotient edges with multiplicity',sorted(parts.items()))
    if k==4:
        expected=[(i+t,j+t) for i in (1,3) for j in (0,2,4) for t in (0,5)]
        expected+=[(i,i+5) for i in (0,2,4)]
    else:expected=2*[(0,1),(2,3)]+[(1,2),(3,0)]
    assert parts==Counter(tuple(sorted(e)) for e in expected)
check(3,60,[(u,u+7,u+14) for u in range(0,60,15)])
f=[(14,11,0),(21,2,5),(42,39,3),(49,4,33),(1,)]
check(4,122,f+[tuple(v+61 for v in p) for p in f])
