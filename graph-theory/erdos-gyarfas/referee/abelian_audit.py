"""Independent finite checks of the abelian lift. Read only submitted example data."""
from pathlib import Path
from itertools import product
from collections import Counter
import ast,subprocess,sys,random
src=Path(__file__).resolve().parent.parent/'computation'
assert __debug__
def assignments():
    rnd=random.Random(515)
    count=Counter()
    for modulus in [(2,2),(2,2,2),(2,4),(3,3),(4,4),(2,6)]:
        H=list(product(*(range(d) for d in modulus)))
        def plus(x,y,s=1):return tuple((a+s*b)%m for a,b,m in zip(x,y,modulus))
        zero=H[0]
        for a,d,b in [(3,1,5),(4,4,4),(8,3,8)]:
            A=list(range(a))+[0]
            B=list(range(a,a+b))+[a]
            D=[0]+list(range(a+b,a+b+d-1))+[a]
            for u,v,t in product(H,repeat=3):
                labels={}
                for chain,S in ((A,u),(B,v),(D,t)):
                    for i,(x,y) in enumerate(zip(chain,chain[1:])):
                        val=S if i==len(chain)-2 else rnd.choice(H)
                        S=plus(S,val,-1)
                        labels[x,y]=val
                        labels[y,x]=plus(zero,val,-1)
                    assert S==zero
                if zero in (u,v):
                    segments=[A if u==zero else B];size=a if u==zero else b;case=1
                elif u==v or plus(u,v)==zero:
                    segments=[A,D,B if plus(u,v)==zero else B[::-1],D[::-1]]
                    size=a+b+2*d;case=2
                else:
                    segments=[A,D,B,D[::-1],A[::-1],D,B[::-1],D[::-1]]
                    size=2*(a+b+2*d);case=3
                x=segments[0][0];sheet=rnd.choice(H);first=(x,sheet);visited=set()
                for seg in segments:
                    assert x==seg[0]
                    for y in seg[1:]:
                        assert (x,sheet) not in visited
                        visited.add((x,sheet));sheet=plus(sheet,labels[x,y]);x=y
                assert first==(x,sheet) and len(visited)==size
                count[case]+=1
    print('noncyclic product groups',sum(count.values()),'zero/equal/generic cases',dict(sorted(count.items())))
def spectrum():
    # Direct closed walks with signed edge counters. No two-half-path test.
    # A net vector of l1 norm h needs at least h further steps to be cancelled.
    root=((),0)
    active={(root,frozenset())};net={};found=Counter()
    def go(at,parent,l):
        w,i=at
        dest=w[:-1] if w and w[-1]==i else w+(i,)
        for v in [(w,i^1),(w,i^2),(dest,i)]:
            if v==parent:continue
            key=min(at,v),max(at,v)
            old=net.get(key,0);val=old+(1 if at<v else -1)
            if val:net[key]=val
            else:net.pop(key)
            if v==root and not net:found[l+1]+=1
            elif l+1+sum(map(abs,net.values()))<=24 and l+1<24:
                state=(v,frozenset(net.items()))
                if state not in active:
                    active.add(state);go(v,at,l+1);active.remove(state)
            if old:net[key]=old
            else:net.pop(key,None)
    go(root,None,0)
    assert set(found)=={20}
    print('square tree through 24, rooted directed simple cycles by length',dict(found))
def example():
    file=src/'abelian_check.py'
    params={t.targets[0].id:ast.literal_eval(t.value) for t in ast.parse(file.read_text()).body
        if isinstance(t,ast.Assign) and isinstance(t.targets[0],ast.Name)}
    P=params['PORTS'];m=params['MOD'];w=params['LABELS']
    assert m==509 and len(w)==30 and len(P)==5
    g=[{} for _ in range(20)]
    def connect(u,v,c):
        assert u!=v and v not in g[u]
        g[u][v]=c%m;g[v][u]=(-c)%m
    for i,p in enumerate(P):
        assert sorted(p)==sorted(set(range(5))-{i})
        for j in range(4):connect(4*i+j,4*i+(j+1)%4,w[4*i+j])
    k=20
    for i in range(5):
        for j in range(i+1,5):
            connect(i*4+P[i].index(j),j*4+P[j].index(i),w[k]);k+=1
    assert all(len(r)==3 for r in g)
    def neigh(x):
        i,s=divmod(x,m)
        return {v*m+(s+c)%m for v,c in g[i].items()}
    actual=subprocess.check_output([sys.executable,'-B',str(file),'--edges']).splitlines()
    edges={tuple(sorted(map(int,row.split()))) for row in actual}
    assert len(edges)==len(actual)==15270
    assert edges=={(x,y) for x in range(20*m) for y in neigh(x) if x<y}
    q=[0];seen={0}
    for x in q:
        for y in neigh(x)-seen:seen.add(y);q.append(y)
    assert len(seen)==20*m
    # Every cycle has a minimum projected vertex. Translate one occurrence to
    # sheet zero. Repeated visits to that fibre in another sheet remain legal.
    counts=Counter()
    for root in range(20):
        path={root*m}
        def dfs(u,s,d):
            for v,c in g[u].items():
                if v<root:continue
                t=(s+c)%m;idx=v*m+t
                if v==root and not t and d+1>=3:counts[d+1]+=1
                if d<15 and idx not in path:
                    path.add(idx);dfs(v,t,d+1);path.remove(idx)
        dfs(root,0,0)
    assert not set(counts)&{4,8,16}
    witness=[6617,7596,7873,6385,7051,242,580,1377,4237,4991,5368,5882,4248,1388,591,
             253,7062,6396,7884,7607,6628,328,666,1463,4323,5957,5443,5066,4312,1452,655,317]
    assert len(witness)==len(set(witness))==32 and all(y in neigh(x) for x,y in zip(witness,witness[1:]+witness[:1]))
    print('509 sheets, n=10180 m=15270 simple connected cubic, C32 verified, spectrum <=16',sorted(counts))
if __name__=='__main__':
    spectrum();example();assignments()
