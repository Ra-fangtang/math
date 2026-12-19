import IsoInduction
open SimpleGraph
open scoped Classical
namespace EG.Pieces
variable {V : Type*} [DecidableEq V]
variable {E F : Edges V} {a b c x : V} {i j k : ℕ} {s : Row}

abbrev Nodes (kind : Kind) := Fin (size kind + 3)

def table (kind : Kind) : Edges (Nodes kind) :=
  ((List.finRange (size kind + 3)).flatMap fun u =>
    ((specimen kind).nb u).map (fun v => s(u,v))).toFinset

theorem table_iff {kind : Kind} {u v : Nodes kind} :
    s(u,v) ∈ table kind ↔ (specimen kind).graph.Adj u v := by
  simp only [table,List.mem_toFinset,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map]
  constructor
  · rintro ⟨w,z,e,h⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact e
    · exact (specimen kind).recip w z e
  · exact fun h => ⟨u,v,h,rfl⟩

/-- The function maps every standard undirected edge to a recorded edge, and
the image contains every recorded edge. We will prove bijectivity separately. -/
def Draw (E : Edges V) (a b c : V) (n : ℕ) : Prop :=
  ∃ kind, size kind = n ∧ ∃ f : Nodes kind → V,
    ({f 0,f 1,f 2} : Finset V) = {a,b,c} ∧ E = (table kind).image (Sym2.map f)

theorem Draw.flip {n} (h : Draw E a b c n) : Draw E a c b n := by
  obtain ⟨k,s,f,q,e⟩ := h
  exact ⟨k,s,f,by rw [q,Finset.pair_comm],e⟩

theorem Draw.swap {n} (h : Draw E a b c n) : Draw E b a c n := by
  obtain ⟨k,s,f,q,e⟩ := h
  exact ⟨k,s,f,by rw [q,Finset.insert_comm],e⟩

def assign (kind : Kind) (labels : Array V) (count : labels.size = size kind + 3)
    (u : Nodes kind) : V := labels[u.val]'(by rw [count]; exact u.isLt)

theorem tab_s : table .s = star 0 1 2 3 := by decide +kernel

theorem draw_s (u : V) (e : E = star a b c u) : Draw E a b c 1 := by
  let f := assign .s #[a,b,c,u] rfl
  refine ⟨.s,rfl,f,rfl,?_⟩
  rw [e,tab_s]
  simp only [star,line,Finset.image_union,Finset.image_singleton,Sym2.map_mk]
  rfl

theorem tab_t : table .t = tee 0 1 2 3 4 := by decide +kernel

theorem draw_t (u v : V) (e : E = tee a b c u v) : Draw E a b c 2 := by
  let f := assign .t #[a,b,c,u,v] rfl
  refine ⟨.t,rfl,f,rfl,?_⟩
  rw [e,tab_t]
  simp only [tee,tri,line,Finset.image_union,Finset.image_singleton,Sym2.map_mk]
  rfl

theorem tab_u : table .u = triple 0 1 2 3 4 5 := by decide +kernel

theorem draw_u (u v w : V) (e : E = triple a b c u v w) : Draw E a b c 3 := by
  let f := assign .u #[a,b,c,u,v,w] rfl
  refine ⟨.u,rfl,f,rfl,?_⟩
  rw [e,tab_u]
  simp only [triple,tri,line,Finset.image_union,Finset.image_singleton,Sym2.map_mk]
  rfl

/-- The 15 larger templates use the same core numbering as PieceBook. The
vertices replacing extended terminals follow the core, in terminal order. -/
def xCore (p q r u v w h : V) := triple p q r u v w ∪ star p q r h
def zCore (z p q l r a b u v l' r' a' b' u' v' : V) :=
  doubleTri p l r a b u v ∪ doubleTri q l' r' a' b' u' v' ∪
    line l l' ∪ line r z ∪ line z r'

theorem SX.core (h : SX E a b c) : ∃ u v w t, E = xCore a b c u v w t := h
theorem SZ.core (h : SZ E a b c) :
    ∃ l r d e u v l' r' d' e' u' v', E = zCore a b c l r d e u v l' r' d' e' u' v' := by
  obtain ⟨l,r,l',r',M,N,⟨d,e,u,v,rfl⟩,⟨d',e',u',v',rfl⟩,rfl⟩ := h
  exact ⟨l,r,d,e,u,v,l',r',d',e',u',v',rfl⟩

macro "map_lines" : tactic => `(tactic|
  (simp only [xCore,zCore,triple,star,doubleTri,tri,extra,ite_true,one_ne_zero,
    ite_false,Finset.union_empty,line,Finset.image_union,Finset.image_singleton,Sym2.map_mk]
   rfl))

end EG.Pieces
