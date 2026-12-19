import IsoShape
open SimpleGraph
open scoped Classical
namespace EG.Pieces
variable {V : Type*} [DecidableEq V]
variable {E F : Edges V} {a b c x : V} {i j k : ℕ} {s : Row}


theorem Layout.asStar (h : Layout E a b c S) : ∃ u, E = star a b c u := by
  generalize eq : S = t at h
  cases h with
  | starG u e => exact ⟨u,e⟩
  | _ => rowsimp; omega

theorem Layout.asT (h : Layout E a b c Ta) : ∃ u v, E = tee a b c u v := by
  generalize eq : Ta = t at h
  cases h with
  | ta u v e => exact ⟨u,v,e⟩
  | _ => rowsimp; omega

theorem Layout.asU (h : Layout E a b c U) : ∃ u v w, E = triple a b c u v w := by
  generalize eq : U = t at h
  cases h with
  | triG u v w e => exact ⟨u,v,w,e⟩
  | _ => rowsimp; omega

theorem Layout.asY (h : Layout E a b c (Yc i j k)) (hi : i ≤ 1) (hj : j ≤ 1) (_hk : k ≤ 1) :
    Extended SY k i j E c a b := by
  generalize eq : Yc i j k = t at h
  cases h with
  | @yc u v w _ _ _ e =>
    have bits : i = u ∧ j = v ∧ k = w := by rowsimp; omega
    obtain ⟨rfl,rfl,rfl⟩ := bits
    exact e
  | _ => rowsimp; omega

theorem same_support (p : Layout E x a b S) (q : Layout F x a b U) :
    Layout (E ∪ F) x a b (X 0 0 0) := by
  obtain ⟨u,rfl⟩ := p.asStar
  obtain ⟨v,w,y,rfl⟩ := q.asU
  refine .Xg (by decide) (by decide) (by decide)
    ⟨x,a,b,_,⟨v,w,y,u,rfl⟩,fun _ => rfl,fun _ => rfl,fun _ => rfl,?_⟩
  edge_nf

theorem add_to_star (p : Layout E x a b S) (c : V) :
    Layout (E ∪ line x a ∪ line x c) a b c Ta := by
  obtain ⟨u,rfl⟩ := p.asStar
  exact .ta u x (by edge_nf)

set_option maxHeartbeats 900000 in
theorem Layout.grow (p : Layout E x a b s) (d : 2 ≤ s.d) (c : V) :
    ∃ t, OK t ∧ Refines (raiseRow s) t ∧ Layout (E ∪ line x c) c a b t := by
  cases p with
  | ta u v e =>
    exact ⟨U,.tri,by unfold Refines Covers; decide,.triG x u v (by rw [e]; edge_nf)⟩
  | @Xg i j k hi hj hk e =>
    have : i = 0 := by rowsimp; omega
    subst i
    refine ⟨_,OK.x 1 j k le_rfl hj hk (by omega),?_,.Xg le_rfl hj hk (e.first c)⟩
    grow_simp
  | @ya i j k hi hj hk e =>
    have : i = 0 := by rowsimp; omega
    subst i
    refine ⟨_,OK.ya 1 j k le_rfl hj hk,?_,.ya le_rfl hj hk (e.first c)⟩
    grow_simp
  | @yb i j k hi hj hk e =>
    have : i = 0 := by rowsimp; omega
    subst i
    refine ⟨_,OK.yb 1 j k le_rfl hj hk,?_,.yb le_rfl hj hk (e.second c)⟩
    grow_simp
  | @yc i j k hi hj hk e =>
    have : i = 0 := by rowsimp; omega
    subst i
    refine ⟨_,OK.yc 1 j k le_rfl hj hk,?_,.yc le_rfl hj hk (e.second c)⟩
    grow_simp
  | @za i j k hi hj hk e =>
    have : i = 0 := by rowsimp; omega
    subst i
    refine ⟨_,OK.z 1 j k le_rfl hj hk,?_,.za le_rfl hj hk (e.first c)⟩
    grow_simp
  | @zb i j k hi hj hk e =>
    have : i = 0 := by rowsimp; omega
    subst i
    refine ⟨_,OK.z 1 j k le_rfl hj hk,?_,.zb le_rfl hj hk (e.second c)⟩
    grow_simp
  | @zc i j k hi hj hk e =>
    have : i = 0 := by rowsimp; omega
    subst i
    refine ⟨_,OK.z 1 j k le_rfl hj hk,?_,.zc le_rfl hj hk (e.second c)⟩
    grow_simp
  | _ => rowsimp; omega

theorem buildZ (p : Layout E x a b (Yc 0 1 i)) (q : Layout F x a c (Yc 1 1 j))
    (hi : i ≤ 1) (hj : j ≤ 1) :
    Layout (E ∪ F) a b c (Z 0 i j) := by
  obtain ⟨l,u,r,M,P,il,xu,_,rfl⟩ := p.asY (by decide) le_rfl hi
  obtain ⟨l',u',r',N,Q,jl,_,_,rfl⟩ := q.asY le_rfl le_rfl hj
  have := xu rfl
  subst u
  refine .za (by decide) hi hj ⟨a,l,l',_,⟨x,r,u',r',M,N,P,Q,rfl⟩,fun _ => rfl,il,jl,?_⟩
  edge_nf

def LeftTriangle (E : Edges V) (x a b : V) (i : ℕ) : Prop :=
  ∃ p u, (i = 0 → p = b) ∧ E = tri u x p ∪ line a u ∪ extra i b p

def RightTriangle (F : Edges V) (x a c : V) (j : ℕ) : Prop :=
  ∃ q v w, (j = 0 → q = c) ∧ F = tri v w q ∪ line a v ∪ line x w ∪ extra j c q

theorem leftStar (h : Layout E x a b S) : LeftTriangle (E ∪ line x b) x a b 0 := by
  obtain ⟨u,rfl⟩ := h.asStar
  exact ⟨b,u,fun _ => rfl,by edge_nf⟩

theorem leftT (h : Layout E x a b Ta) : LeftTriangle E x a b 1 := by
  obtain ⟨u,v,rfl⟩ := h.asT
  exact ⟨v,u,by simp,by edge_nf⟩

theorem rightT (h : Layout E x a c Tc) : RightTriangle E x a c 0 := by
  have t : Layout E c x a Ta := h.flip.swap
  obtain ⟨u,v,rfl⟩ := t.asT
  exact ⟨c,v,u,fun _ => rfl,by edge_nf⟩

theorem rightU (h : Layout E x a c U) : RightTriangle E x a c 1 := by
  obtain ⟨u,v,w,rfl⟩ := h.asU
  exact ⟨w,v,u,by simp,by edge_nf⟩

theorem buildY (p : LeftTriangle E x a b i) (q : RightTriangle F x a c j)
    (hi : i ≤ 1) (hj : j ≤ 1) : Layout (E ∪ F) a b c (Ya 0 i j) := by
  obtain ⟨l,u,il,rfl⟩ := p
  obtain ⟨r,v,w,jr,rfl⟩ := q
  refine .ya (by decide) hi hj ⟨a,l,r,_,⟨u,v,x,w,rfl⟩,fun _ => rfl,il,jr,?_⟩
  edge_nf

end EG.Pieces
