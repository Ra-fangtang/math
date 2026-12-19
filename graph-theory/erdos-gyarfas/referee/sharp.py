"""Check the supplied edges, with explicit upper and lower certificates."""
from pathlib import Path
from itertools import combinations
import random, json
root=Path(__file__).resolve().parent
assert __debug__
def read(k,n):
    g={i:set() for i in range(n)}
    lines=(root.parent/'computation'/f'sharp{k}.edges').read_text().splitlines()
    for s in lines:
        x,y=map(int,s.split())
        assert x!=y and y not in g[x]
        g[x].add(y);g[y].add(x)
    assert len(lines)==3*n//2 and all(len(a)==3 for a in g.values())
    assert len(dist(g,0,set(g)))==n
    return g
def dist(g,u,allow):
    d={u:0};q=[u]
    for v in q:
        for w in g[v]&allow-d.keys():
            d[w]=1+d[v];q.append(w)
    return d
def upper(g,k):
    # Construct bags by elimination. Then test the decomposition axioms independently.
    h={u:set(g[u]) for u in g};bags={};order=[];tree=[]
    while h:
        def score(v):
            return (sum(j not in h[i] for i,j in combinations(h[v],2)),len(h[v]),v)
        x=min(h,key=score) if k==3 else max(h)
        a=h.pop(x);bags[x]=a|{x};order.append(x)
        for y in a:
            h[y]|=a
            h[y]-={x,y}
    for x in order[:-1]:
        y=min(bags[x]-{x},key=order.index)
        tree.append((x,y))
        assert order.index(x)<order.index(y)
    assert max(map(len,bags.values()))==k+1
    for u in g:
        occ={a for a,s in bags.items() if u in s}
        assert occ and sum(a in occ and b in occ for a,b in tree)==len(occ)-1
        assert all(any(v in bags[a] for a in occ) for v in g[u])
    return {'elimination_order':order,'bags':[sorted(bags[i]) for i in g],'tree':tree}
def lower(g,k):
    # Greedily contract a low degree vertex into a neighbour with few common neighbours.
    h={u:set(g[u]) for u in g};r=random.Random(1);parts={v:{v} for v in g}
    while min(map(len,h.values()))<k:
        d=min(map(len,h.values()))
        x=r.choice([v for v in h if len(h[v])==d])
        y=min(sorted(h[x]),key=lambda i:(len(h[i]&h[x]),len(h[i]),r.random()))
        parts[y]|=parts.pop(x)
        for w in h.pop(x):
            h[w].remove(x)
            if w!=y:h[y].add(w);h[w].add(y)
    blocks=list(parts.values())
    assert set.union(*blocks)==set(g) and sum(map(len,blocks))==len(g)
    assert all(set(dist(g,min(s),s))==s for s in blocks)
    minor=[set() for s in blocks]
    for i,j in combinations(range(len(blocks)),2):
        if any(g[x]&blocks[j] for x in blocks[i]):minor[i].add(j);minor[j].add(i)
    assert min(map(len,minor))==k
    print('minor order',len(minor),'degrees',sorted(map(len,minor)))
    return {'branch_sets':[sorted(s) for s in blocks],'minor':[sorted(s) for s in minor]}
def cycles(g,bound):
    # Count each simple cycle through the bound once (minimum vertex + orientation).
    count=[0]*(bound+1);first={}
    for start in g:
        path=[start];used={start}
        def dfs(u):
            if len(path)>2 and start in g[u] and path[1]<path[-1]:
                count[len(path)]+=1
                first.setdefault(len(path),path[:])
            if len(path)<bound:
                for v in g[u]:
                    if v>start and v not in used:
                        path.append(v);used.add(v);dfs(v);used.remove(v);path.pop()
        dfs(start)
    print('cycle counts through',bound,count[3:])
    return count,first
def mirror(g):
    f=set(range(61))
    assert {(u,v) for u in f for v in g[u]-f}=={(x,x+61) for x in (0,1,3)}
    assert all({v+61 for v in g[u]&f}==g[u+61]-f for u in f)
    d=[dist(g,u,f)[v] for u,v in combinations([0,1,3],2)]
    assert d==[8,11,8];print('port distances',d)
    def get(p,target):
        if p[-1]==target:return p if len(p)==16 else None
        if len(p)<16:
            for u in sorted(g[p[-1]]&f-set(p),reverse=True):
                w=get(p+[u],target)
                if w:return w
    p=get([1],3)
    return p+[u+61 for u in p[::-1]]
for k,n in [(3,60),(4,122)]:
    g=read(k,n);cert=upper(g,k);cert.update(lower(g,k))
    count,first=cycles(g,16)
    absent=[4,8] if k==3 else [4,8,16]
    assert all(count[d]==0 for d in absent)
    c=first[16] if k==3 else mirror(g)
    assert len(set(c))==len(c)==2**(k+1)
    assert all(x in g[y] for x,y in zip(c,c[1:]+c[:1]))
    cert.update(cycle=c,counts_through_16=count)
    assert (root/f'sharp{k}-certificate.json').read_text(encoding='utf8') == json.dumps(cert,indent=1), 'certificate differs'
    print(f'n={n} m={3*n//2} simple connected cubic tw={k} absent={absent} C{len(c)}={c}')
