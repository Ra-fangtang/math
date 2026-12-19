"""Minor lower bounds for two constructions in arXiv:1403.5636 pp. 3-4.
Expand each replaced vertex to a triangle minor with one port per corner.
Then contract all the old matching edges, merging the three at an unreplaced
vertex into one vertex. The H7 cycle u-c-v-a-b-w-d-u supplies the triangle.
"""
from itertools import combinations
from functools import lru_cache
assert __debug__
def quotient(edges,exception=None):
    nodes=[set(e) for e in edges if exception not in e]
    if exception is not None:
        nodes.append(set.union(*(set(e) for e in edges if exception in e))-{exception})
    return [{j for j,y in enumerate(nodes) if i!=j and x&y} for i,x in enumerate(nodes)]
def small(g,k):
    @lru_cache(None)
    def ok(left):
        if not left:return True
        for v in sorted(left):
            # Remaining neighbours in the fill graph are the remaining endpoints
            # of all paths whose internal vertices have been removed.
            seen={v};queue=[v];nb=set()
            for u in queue:
                for w in g[u]-seen:
                    if w in left:nb.add(w)
                    else:seen.add(w);queue.append(w)
            if len(nb)<=k and ok(left-{v}):return True
        return False
    result=ok(frozenset(range(len(g))))
    return result,ok.cache_info().currsize
g=quotient(list(combinations(range(4),2)))
assert len(g)==6 and {len(r) for r in g}=={4}
print('Exoo p.3 K4 replacement of order 24: octahedron minor, tw >= 4')
P=[(i,(i+1)%5) for i in range(5)]+[(i,i+5) for i in range(5)]+[(i+5,5+(i+2)%5) for i in range(5)]
B=[e for e in P if 0 not in e]+[(0,1),(10,4),(11,5),(0,10),(10,11),(11,0)]
assert all(sum(v in e for e in B)==3 for v in range(12))
for i in range(12):
    g=quotient(B,i)
    yes,states=small(g,4)
    assert len(g)==16 and not yes
    print('G78 singleton',i,'minor n=16 width-4 elimination',yes,'states',states)
print('all orientations and singleton choices have tw >= 5')
