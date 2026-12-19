import Width3Pieces
open SimpleGraph
open scoped Classical
namespace EG

def Clear (l h : ℕ) :=
  (h < 4 ∨ 4 < l) ∧ (h < 8 ∨ 8 < l) ∧ (h < 16 ∨ 16 < l)

def Apart (p q : Band) := Clear (p.lo + q.lo) (p.hi + q.hi)
def Avoid (p q : Band) :=
  Clear (p.lo + q.lo) (p.clean + q.hi) ∧ Clear (p.lo + q.lo) (p.hi + q.clean)

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {I J K : Finset V}
  {a b c d x : V} {l h j k : ℕ}

theorem ranges_clear (hn : ¬ Hit G)
    (p : RangeP G I a b l h) (q : RangeP G J a b j k)
    (dis : Disjoint I J) (ai : a ∉ I) (aj : a ∉ J) (bi : b ∉ I) (bj : b ∉ J)
    (ne : a ≠ b) (ok : l ≤ h) (ok' : j ≤ k) : Clear (l+j) (h+k) := by
  have H : ∀ n, 3 ≤ n → l+j ≤ n → n ≤ h+k → HasSimpleCycleOfLen G n := by
    intro n dn u v
    let i := min h (n-j)
    have c₁ : l ≤ i := by unfold i; omega
    have c₂ : i ≤ h := by unfold i; omega
    have c₃ : j ≤ n-i := by unfold i; omega
    have c₄ : n-i ≤ k := by unfold i; omega
    have e : i + (n-i) = n := by unfold i; omega
    have ht := (p i c₁ c₂).close (q _ c₃ c₄) dis ai aj bi bj ne (by omega)
    rwa [e] at ht
  unfold Clear
  refine ⟨?_,?_,?_⟩
  · by_contra f; exact hn (.inl (H 4 (by decide) (by omega) (by omega)))
  · by_contra f; exact hn (.inr (.inl (H 8 (by decide) (by omega) (by omega))))
  · by_contra f; exact hn (.inr (.inr (H 16 (by decide) (by omega) (by omega))))

theorem edge_block (hn : ¬ Hit G) (p : RangeP G I a b l h)
    (ai : a ∉ I) (bi : b ∉ I) (e : G.Adj a b) (ok : l ≤ h) :
    Clear (l+1) (h+1) :=
  ranges_clear hn p (edge e) (by simp) ai (by simp) bi (by simp) e.ne ok le_rfl

theorem load_union (G : SimpleGraph V) (x : V) (h : Disjoint I J) :
    load G (I ∪ J) x = load G I x + load G J x := by
  unfold load
  rw [Finset.filter_union, Finset.card_union_of_disjoint
    (h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]

theorem load_add (I : Finset V) (e : G.Adj a x) (hx : x ∉ I) :
    load G (insert x I) a = load G I a + 1 := by
  unfold load
  simp [Finset.filter_insert,e,hx]

theorem load_skip (I : Finset V) (e : ¬G.Adj a x) :
    load G (insert x I) a = load G I a := by
  unfold load
  simp [Finset.filter_insert,e]

theorem load_zero [Fintype V] (ho : a ∉ I) (hb : a ∉ bd G I) : load G I a = 0 := by
  unfold load
  apply Finset.card_eq_zero.mpr
  exact Finset.eq_empty_of_forall_notMem fun y hy =>
    hb ((mem_bd G).mpr ⟨ho,y,Finset.mem_filter.mp hy⟩)

omit [DecidableEq V] in
theorem load_total [Fintype V] (x : V) :
    load G Finset.univ x = G.degree x := by
  rw [← G.card_neighborFinset_eq_degree]
  unfold load
  congr 1
  ext u
  simp [mem_neighborFinset]

theorem split_degree [Fintype V] (I : Finset V)
    (deg : 3 ≤ G.degree x) : 3 ≤ load G I x + load G (bd G (insert x I)) x := by
  rw [← load_total] at deg
  unfold load at *
  apply deg.trans
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro u hu
  have e := (Finset.mem_filter.mp hu).2
  by_cases ui : u ∈ I
  · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨ui,e⟩))
  · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr
      ⟨(mem_bd G).mpr ⟨by simp [Ne.symm e.ne,ui],x,by simp,e.symm⟩,e⟩))

end EG
