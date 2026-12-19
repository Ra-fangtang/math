"""Independent finite stress checks. The universal inequalities are proved in REPORT.md."""
from fractions import Fraction as R
from itertools import product,combinations
from pathlib import Path
assert __debug__
beta,K=R(1,8),R(1,32)
u=K/(1-beta);w=R(1,2)+R(1,2)*R(1,2)
upper=beta*(u+w)+3*K
lower=1-u-w
assert (u,w,upper,lower)==(R(1,28),R(3,4),R(43,224),R(3,14))
print('U/n <=',u,'W/n <=',w,'upper',upper,'lower',lower,'gap',lower-upper)
# log(2)>2/3 by the tangent to 1/x at 3/2 on [1,2].
assert 36*32==1152 and 36*2+19==91
assert 32*1152+32*91/R(2,3)==41232<42000 and R(3,2)*42000==63000
print('separator coefficients: 41232 < 42000, scaled 63000')
# For arbitrary crossing step d and return length h, the most adverse
# pre-step F is ceil(3q/4)-1. Maximize over d,h and active transitions.
trials=0
for D in range(2,514,2):
    for q in range(24*D+12,24*D+12+2048):
        start=(3*q+3)//4
        assert start>1 and start-1<3*R(q,4)<=start
        assert (start-1)+2*D+(2*D+1)+(2*D+2)<q
        assert 4*start>=3*q and start<=-(-3*q//4)
        trials+=1
    t=36*D+18
    assert 4*t==3*2*(24*D+12)
    power=1<<((24*D+11).bit_length())
    assert 24*D+12<=power<=4*t//3
print('threshold stress cases',trials)
# All active sets allowed by the weaker assumption, even consecutive inactive vertices.
# By relabelling each triangle, port 0 is the input, 1 (or 0) is its exit.
# Enumerate both choices at all active sites, rather than one per length.
patterns=walks=0
for r in range(3,11):
    for active in product((0,1),repeat=r):
        a=sum(active)
        if 2*a<r:continue
        patterns+=1
        assert 3*(r+2*a)>=4*(r+a)
        links={frozenset((3*i+active[i],3*((i+1)%r))) for i in range(r)}
        got=set()
        for choices in product((0,1),repeat=a):
            it=iter(choices);cycle=[]
            for i,b in enumerate(active):
                cycle.append(3*i)
                if b:
                    if next(it):cycle.append(3*i+2)
                    cycle.append(3*i+1)
            assert len(set(cycle))==len(cycle)
            assert all(x//3==y//3 or frozenset((x,y)) in links for x,y in zip(cycle,cycle[1:]+cycle[:1]))
            got.add(len(cycle));walks+=1
        assert got==set(range(r+a,r+2*a+1))
print('all half-active patterns r=3..10',patterns,'explicit simple lifts',walks)
# Check path closure when one or both within-set distances are zero.
tested=0
for d,h1,h2 in product(range(2,35),range(33),range(33)):
    path=[('R',0)]+[('I',i) for i in range(1,d)]+[('A',0)]
    ret=[('A',i) for i in range(h1+1)]+[('R',i) for i in range(h2,-1,-1)]
    c=path+ret[1:-1]
    assert len(set(c))==len(c)==d+h1+h2+1
    assert len(c)-(len(path)-2)==h1+h2+2
    assert not (set(path[1:-1])&set(ret))
    tested+=1
print('abstract disjoint path closure cases',tested)
# A counterexample to automatic disjointness in the motivating sentence, line 89.
E=[(0,x) for x in range(1,5)]+[(1,2),(3,4)]+[(x,x+4) for x in range(1,5)]
g=[set() for _ in range(9)]
for i,j in E:g[i].add(j);g[j].add(i)
assert [len(row) for row in g]==[4,3,3,3,3,1,1,1,1]
assert [g[i]&set(range(1,5)) for i in range(1,5)]==[{2},{1},{4},{3}]
cycles=set()
def search(p):
    for v in g[p[-1]]:
        if v==p[0] and len(p)>=3:cycles.add(frozenset(p))
        if v not in p:search(p+[v])
for v in range(9):search([v])
assert cycles=={frozenset({0,1,2}),frozenset({0,3,4})}
print('shared-centre graph, only cycles',sorted(sorted(c) for c in cycles),'edges',E)
