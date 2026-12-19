"""Generate path witnesses for the 18 terminal graphs in treewidth3.md, sections 2-3."""
from pathlib import Path

def triangle(i,j,k):
    return [(i,j),(j,k),(k,i)]

def y(p,q,r,a,b,u,v):
    return triangle(a,u,q)+triangle(b,v,r)+[(p,a),(p,b),(u,v)]

# The first slot in Y is p. In Z it is z.
seeds={
    'S': [(0,3),(1,3),(2,3)],
    'T': triangle(0,3,4)+[(1,3),(2,4)],
    'U': triangle(3,4,5)+[(i,i+3) for i in range(3)],
    'X': triangle(3,4,5)+[(i,i+3) for i in range(3)]+[(i,6) for i in range(3)],
    'Y': y(0,1,2,3,4,5,6),
    'Z': y(1,3,4,5,6,7,8)+y(2,9,10,11,12,13,14)+[(3,9),(4,0),(0,10)]
}

def make(shape,bits):
    edges=seeds[shape]
    n=max(max(e) for e in edges)+1
    for i,b in enumerate(bits):
        if b:
            edges=[(n if u==i else u,n if v==i else v) for u,v in edges]+[(n,i)]
            n+=1
    g=[[] for _ in range(n)]
    for u,v in edges:
        g[u].append(v)
        g[v].append(u)
    return list(map(sorted,g))

def routes(g,a,b,lo,hi,m):
    found={}
    def step(path):
        d=len(path)-1
        if path[-1]==b:
            if lo<=d<=hi and (d>m or min(path[1:-1])>=3):
                found[d]=path[1:-1]
            return
        if d<hi:
            for w in g[path[-1]]:
                if w not in path:
                    step(path+[w])
    step([a])
    return [found[n] for n in range(lo,hi+1)]

def interval(shape,bits,a,b):
    if shape=='S':return 2,2,2
    if shape=='T':return (2,3,3) if a==0 else (3,4,3)
    if shape=='U':return 3,4,4
    d=bits[a]+bits[b]
    if shape=='X':return (2+d,6+d,4+d)
    if shape=='Y':return (2+d if a==0 else 3+d,6+d,5+sum(bits))
    if shape=='Z':return (5+d,14+d,13+d)
    raise ValueError(shape)

def book():
    data=[]
    for s in 'STUXYZ':
        options=['000'] if s in 'STU' else (['100','110','111'] if s=='X' else ['000','010','011','100','110','111'])
        for opt in options:
            bits=tuple(map(int,opt))
            g=make(s,bits)
            key=s.lower()+(opt if s in 'XYZ' else '')
            val={'S':'S','T':'Ta','U':'U','X':'X','Y':'Ya','Z':'Z'}[s]
            ok={'S':'star','T':'ta','U':'tri','X':'x','Y':'ya','Z':'z'}[s]
            if s in 'XYZ':
                val+=' '+' '.join(opt)
                ok+=' '+' '.join(opt)+' (by decide) (by decide) (by decide)'+(' (by decide)' if s=='X' else '')
            data.append((key,val,len(g)-3,ok))
    assert len(data)==18
    out="""-- Generated from the six seed graphs and extensions by piece_book.py.
import PieceCheck
namespace EG.Pieces

/-- X bits indicate extended leaves. The leading bit for Y is p and for Z is z.
The last two positions in Y and Z are interchangeable. -/
inductive Kind where
"""
    out+=''.join(f'  | {key}\n' for key,*_ in data)
    out+='  deriving DecidableEq, Repr\n\ndef size : Kind → ℕ\n'
    out+=''.join(f'  | .{key} => {n}\n' for key,val,n,ok in data)
    out+='\ndef row : Kind → Row\n'
    out+=''.join(f'  | .{key} => {val}\n' for key,val,n,ok in data)
    out+='\ntheorem allowed (kind : Kind) : OK (row kind) := by\n  cases kind\n'
    out+=''.join(f'  · exact .{ok}\n' for key,val,n,ok in data)
    out+='\nset_option maxHeartbeats 1200000\n'
    for key,val,n,ok in data:
        s=key[0].upper()
        bits=tuple(map(int,key[1:] or '000'))
        g=make(s,bits)
        interior=[3]
        for u in interior:
            for v in g[u]:
                if v>=3 and v not in interior:
                    interior.append(v)
        assert len(interior)==n
        out+=f"""\ndef ex_{key} : Concrete {n} ({val}) where
  nb u := (#{g} : Array (List (Fin {n+3})))[u.val]'(by exact u.isLt)
  inside := {interior}
"""
        for part,a,b in [('ab',0,1),('ac',0,2),('bc',1,2)]:
            ls=routes(g,a,b,*interval(s,bits,a,b))
            out+=f'  {part} := {ls}\n'
        for prop in 'recip loop partition terms deg first step size da db dc checkAB checkAC checkBC'.split():
            out+=f'  {prop} := by decide +kernel\n'
    out+='\ndef specimen : (kind : Kind) → Concrete (size kind) (row kind)\n'
    out+=''.join(f'  | .{key} => ex_{key}\n' for key,*_ in data)
    out+="""
theorem section3 (kind : Kind) :
    Model (specimen kind).graph (specimen kind).inside.toFinset 0 1 2 (row kind) :=
  (specimen kind).model

end EG.Pieces
"""
    Path("PieceBook.lean").write_text(out,encoding="utf8")

if __name__ == "__main__":
    book()

