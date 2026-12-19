"""No package imports. Run with Python 3.10+. Build all pieces before reading types3."""
from itertools import combinations, permutations, product
from collections import Counter
from pathlib import Path
import json, csv, io
here=Path(__file__).resolve().parent
src=here.parent/'computation'
assert __debug__

def graph(n,edges):
    a=[0]*n
    for u,v in edges:
        assert 0<=u<n and 0<=v<n and u!=v and not (a[u]>>v&1)
        a[u]|=1<<v
        a[v]|=1<<u
    return tuple(a)
def bits(s):
    while s:
        bit=s&-s
        yield bit.bit_length()-1
        s-=bit
def edges(a):
    return [(i,j) for i,s in enumerate(a) for j in bits(s) if i<j]
def relabel(a,new,n):
    return graph(n,[(new[x],new[y]) for x,y in edges(a)])
def triangle(i,j,k): return [(i,j),(j,k),(k,i)]
def why(p,q,r,i):
    A,B,C,D=range(i,i+4)
    return triangle(A,C,q)+triangle(B,D,r)+[(p,A),(p,B),(C,D)]
base={
 'S':graph(4,[(3,t) for t in range(3)]),
 'T':graph(5,triangle(0,3,4)+[(1,3),(2,4)]),
 'U':graph(6,triangle(3,4,5)+[(t,t+3) for t in range(3)]),
 'X':graph(7,triangle(3,4,5)+[(t,t+3) for t in range(3)]+[(t,6) for t in range(3)]),
 'Y':graph(7,why(0,1,2,3)),
 'Z':graph(15,why(0,3,4,7)+why(1,5,6,11)+[(3,5),(4,2),(2,6)])}
def extend(a,mask):
    new=list(range(len(a)))
    extra=[]
    for t in bits(mask):
        new[t]=len(a)+len(extra)
        extra.append((t,new[t]))
    return graph(len(a)+len(extra),extra+[(new[i],new[j]) for i,j in edges(a)])
def lengths(a,s,t,omit):
    stack=[(s,1<<s)];out=set()
    while stack:
        u,seen=stack.pop()
        if u==t: out.add(seen.bit_count()-1)
        else: stack.extend((v,seen|1<<v) for v in bits(a[u]&~(omit|seen)))
    return out
def promises(name,i,j,t):
    r=lambda x,y:set(range(x+t,y+t+1))
    if name=='S':return {2},{2}
    if name=='T':return ({2,3},{2,3}) if i==0 else ({3,4},{3})
    if name=='U':return {3,4},{3,4}
    if name=='X':return r(2,6),r(2,4)
    if name=='Y':return r(2+(i!=0),6),r(2+(i!=0),5)
    assert name=='Z'
    return set(range(7,15)),set(range(7,14))
def tables():
    listed=[];rows=[];extra=0
    for name,a in base.items():
        for m in range(8 if name in 'XYZ' else 1):
            h=extend(a,m)
            if (name,m)!=('X',0):listed.append((name,m,h))
            for i,j in combinations(range(3),2):
                t=sum(m>>u&1 for u in (i,j))
                for avoid,want in enumerate(promises(name,i,j,t)):
                    got=lengths(h,i,j,avoid<<(3-i-j))
                    assert want<=got,(name,m,i,j,avoid,want-got)
                    extra+=got!=want
                    rows.append([name,m,i,j,t,avoid,' '.join(map(str,sorted(want))),' '.join(map(str,sorted(got)))])
                    if not avoid and name!='S':assert got&{3,7}
    with io.StringIO(newline='') as f:
        w=csv.writer(f);w.writerow('piece extension_mask i j t avoid_third promised actual'.split());w.writerows(rows)
        assert f.getvalue().splitlines() == (here/'paths.csv').read_text(encoding='utf8').splitlines(), 'path table differs'
    print('path rows',len(rows),'guarantee failures 0, strict supersets',extra)
    return listed

def iso(a,b):
    if len(a)!=len(b):return False
    def color(g,x):return (x<3,g[x].bit_count(),sorted((y<3,g[y].bit_count()) for y in bits(g[x])))
    cand=[[j for j in range(len(b)) if color(a,i)==color(b,j)] for i in range(len(a))]
    if not all(cand):return False
    order=sorted(range(len(a)),key=lambda x:len(cand[x]))
    def match(i,assigned):
        if i==len(a):return True
        u=order[i]
        for v in cand[u]:
            if v not in assigned.values() and all((a[u]>>x&1)==(b[v]>>y&1) for x,y in assigned.items()):
                if match(i+1,{**assigned,u:v}):return True
        return False
    return match(0,{})
def forbidden(a):
    # A cycle involving multiple children or new edges uses at least one slot.
    # Search by increasing length to expose short obstructions first.
    for cap in (4,8,16):
        if cap>len(a):break
        for s in range(4):
            if a[s].bit_count()<2:continue
            root=1<<s
            def walk(u,used,left):
                if left==1:return a[u]&root
                more=a[u]&~used
                while more:
                    v=more&-more
                    if walk(v.bit_length()-1,used|v,left-1):return True
                    more-=v
                return False
            if walk(s,(root<<1)-1,cap):return True
    return False
def join(g,h,p):
    embed=p+tuple(range(len(g),len(g)+len(h)-3))
    b=relabel(h,embed,len(g)+len(h)-3)
    return tuple((g[x] if x<len(g) else 0)|row for x,row in enumerate(b))

def close():
    # No named pieces or input list here. Sort the placement indices backwards
    # only to remove permutations of children. Include equality at each step.
    found=[];ports=[];unions=Counter();trials=Counter();productions=[];pairs=[]
    def visit(g,children,candidates):
        unions[len(children)]+=1
        if len(children)==2:pairs.append(children)
        for mask in range(8):
            if g[0].bit_count()+mask.bit_count()<3:continue
            a=list(g)
            for j in bits(mask<<1):
                a[0]|=1<<j;a[j]|=1
            if mask and forbidden(a):continue
            assert all(a[1:4]),('small terminal set',children,mask)
            a=relabel(a,[3,0,1,2]+list(range(4,len(a))),len(a))
            index=next((i for i,h in enumerate(found) if iso(a,h)),len(found))
            if index==len(found):found.append(a)
            productions.append((children,mask,index))
        good=[]
        for it in candidates:
            idx,p=it
            u=join(g,found[idx],p)
            trials[len(children)+1]+=1
            if not forbidden(u):good.append((it,u))
        nexts=[]
        for it,u in good:
            nexts.append(it)
            visit(u,children+(it,),nexts)
    blank=(0,0,0,0)
    visit(blank,(),[])
    i=0
    while i<len(found):
        for p in permutations(range(4),3):
            if 0 not in p:continue
            it=(i,p);ports.append(it)
            visit(join(blank,found[i],p),(it,),ports)
        i+=1
    print('from empty, distinct',len(found),'placements',len(ports),'unions',dict(unions),
          'candidate attempts',dict(trials),'legal finishes',len(productions))
    assert not any(d>2 for d in unions)
    return found,pairs,productions

def compare(found,pairs,prods,listed):
    def row(g):
        ids=[i for i,h in enumerate(found) if iso(g,h)]
        assert len(ids)==1
        return ids[0]
    raw=json.loads((src/'types3.json').read_bytes())
    indices=[row(graph(r['n'],r['edges'])) for r in raw if r['b']==3]
    assert len(indices)==len(raw)==len(found)==18 and len(set(indices))==18
    names={}
    for name,m,h in listed:
        i=row(h)
        assert names.setdefault(i,name)==name
    assert len(names)==18
    print('types3.json bijection, generated id -> row', [indices.index(i) for i in range(18)])
    print('named types',dict(Counter(names.values())))
    def classify(ch,mask=None):
        if not ch:return 'base','S'
        i,p=ch[0];a=found[i];X=names[i]
        if len(ch)==1:
            if mask is not None:
                other=set(p)-{0}
                new=set(bits(mask<<1))
                assert len(new-other)==1
                if X=='S':assert len(new&other)==1
                else:assert not new&other and a[p.index(0)].bit_count()==2 and X!='U'
            return 'single '+X,{'S':'T','T':'U'}.get(X,X)
        assert len(ch)==2
        j,q=ch[1];b=found[j];Y=names[j]
        shared=set(p)&set(q)
        if len(shared)==3:
            assert {X,Y}=={'S','U'}
            if mask is not None:assert set(bits(mask<<1))==set(range(4))-shared
            return 'equal SU','X'
        assert len(shared)==2
        y=next(iter(shared-{0}))
        def pathset(g,s):return lengths(g,s.index(0),s.index(y),0)
        aa,bb=pathset(a,p),pathset(b,q)
        if X in 'STU' and Y in 'STU':
            assert (2 in aa)!=(2 in bb)
            if 2 in bb:a,b,p,q,X,Y=b,a,q,p,Y,X
            assert X in 'ST' and Y in 'TU'
            if mask is not None:
                only=next(iter(set(p)-shared))
                assert mask==(1<<(only-1) if X=='S' else 0)
                if X=='T':assert a[p.index(0)].bit_count()==2
            return 'strong/weak '+X+Y,'Y'
        assert X==Y=='Y' and sorted([sorted(aa),sorted(bb)])==[[4,5,6,7],[5,6,7,8]]
        if mask is not None:
            assert mask==0
            if 4 in bb:a,b,p,q=b,a,q,p
            assert a[p.index(0)].bit_count()==2
        return 'two Y','Z'
    print('surviving pairs',dict(Counter(classify(c)[0] for c in pairs)))
    counts=Counter()
    for ch,mask,i in prods:
        kind,label=classify(ch,mask)
        assert names[i]==label,(ch,mask,i,kind,label)
        counts[kind+' -> '+label]+=1
    print('legal finishes by case',dict(counts))
    print('no unmatched pair, triple or output')
if __name__=='__main__':
    found,pairs,productions=close()
    compare(found,pairs,productions,tables())
