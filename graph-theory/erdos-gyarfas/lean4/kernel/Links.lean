import Defs
open SimpleGraph

namespace EG
variable {V : Type*} {G : SimpleGraph V} {a b c x : V}
  {I J K : Finset V} {l h l' h' n m : ℕ}

theorem walk_of_chain (a b : V) (L : List V)
    (p : (a :: (L ++ [b])).IsChain G.Adj) :
    ∃ w : G.Walk a b, w.support = a :: (L ++ [b]) := by
  induction L generalizing a with
  | nil => exact ⟨.cons (List.isChain_cons_cons.mp p).1 .nil, rfl⟩
  | cons v vs ih =>
    obtain ⟨e,q⟩ := List.isChain_cons_cons.mp p
    obtain ⟨w,hw⟩ := ih v q
    exact ⟨.cons e w, by rw [Walk.support_cons,hw]; rfl⟩

theorem chain_cycle {L : List V} (p : (a :: (L ++ [a])).IsChain G.Adj)
    (nd : (a :: L).Nodup) (sz : L.length + 1 = n) (hn : 3 ≤ n) :
    HasSimpleCycleOfLen G n := by
  match L with
  | [] => simp at sz; omega
  | [b] => simp at sz; omega
  | b :: c :: l =>
    obtain ⟨e,q⟩ := List.isChain_cons_cons.mp p
    obtain ⟨f,q'⟩ := List.isChain_cons_cons.mp q
    obtain ⟨w,hw⟩ := walk_of_chain c a l q'
    refine ⟨a, .cons e (.cons f w), (Walk.cons_isCycle_iff _ _).mpr ⟨?_,?_⟩, ?_⟩
    · rw [Walk.isPath_def, Walk.support_cons, hw]
      simp only [List.nodup_cons,List.mem_cons, List.nodup_append, List.mem_append] at nd ⊢
      grind
    · rw [Walk.edges_cons, List.mem_cons, Sym2.eq_iff]
      intro hs
      rcases hs with (h|h)|h
      · exact e.ne h.1
      · exact (List.nodup_cons.mp nd).1 (by simp [h.1])
      · have := w.snd_mem_support_of_mem_edges h
        rw [hw] at this
        simp only [List.nodup_cons,List.mem_cons,List.mem_append] at nd this
        grind
    · have := w.length_support
      rw [hw] at this
      simp only [Walk.length_cons,List.length_cons,List.length_append,List.length_nil] at this sz ⊢
      omega

/-- Interior vertices distinct and in I. The endpoints are kept outside I in every use. -/
def Link (G : SimpleGraph V) (I : Finset V) (a b : V) (n : ℕ) : Prop :=
  ∃ L : List V, (a :: (L ++ [b])).IsChain G.Adj ∧ L.Nodup ∧
    (∀ z ∈ L, z ∈ I) ∧ L.length + 1 = n

theorem Link.rev (p : Link G I a b n) : Link G I b a n := by
  obtain ⟨L,q,d,s,e⟩ := p
  refine ⟨L.reverse,?_,List.nodup_reverse.mpr d,by simpa using s,by simpa using e⟩
  have h := (List.isChain_reverse (R := G.Adj)).mpr (q.imp fun _ _ f => f.symm)
  simpa using h

theorem Link.mono (p : Link G I a b n) (h : I ⊆ K) : Link G K a b n := by
  obtain ⟨L,q,d,s,e⟩ := p
  exact ⟨L,q,d,fun z hz => h (s z hz),e⟩

theorem Link.join [DecidableEq V] (p : Link G I a x n) (q : Link G J x b m)
    (dis : Disjoint I J) (xi : x ∉ I) (xj : x ∉ J) :
    Link G (insert x (I ∪ J)) a b (n+m) := by
  obtain ⟨L,c₁,d₁,s₁,e₁⟩ := p
  obtain ⟨R,c₂,d₂,s₂,e₂⟩ := q
  refine ⟨L ++ x :: R,?_,?_,?_,by simp; omega⟩
  · have tmp := (List.isChain_split (l₁ := a :: L) (c := x) (l₂ := R ++ [b])).mpr ⟨c₁,c₂⟩
    simpa using tmp
  · rw [List.nodup_append]
    refine ⟨d₁,List.nodup_cons.mpr ⟨fun h => xj (s₂ x h), d₂⟩,?_⟩
    intro z hz t ht he
    subst t
    rcases List.mem_cons.mp ht with rfl|h
    · exact xi (s₁ _ hz)
    · exact Finset.disjoint_left.mp dis (s₁ _ hz) (s₂ _ h)
  · simp only [List.mem_append,List.mem_cons,Finset.mem_insert,Finset.mem_union]
    grind

theorem Link.close [DecidableEq V] (p : Link G I a b n) (q : Link G J a b m)
    (dis : Disjoint I J) (ai : a ∉ I) (aj : a ∉ J) (bi : b ∉ I) (bj : b ∉ J)
    (ne : a ≠ b) (sz : 3 ≤ n+m) : HasSimpleCycleOfLen G (n+m) := by
  obtain ⟨L,c,d,s,e⟩ := p.join q.rev dis bi bj
  apply chain_cycle c _ e sz
  exact List.nodup_cons.mpr ⟨fun h => (by simpa [ne,ai,aj] using s a h),d⟩

def RangeP (G : SimpleGraph V) (I : Finset V) (a b : V) (l h : ℕ) : Prop :=
  ∀ n, l ≤ n → n ≤ h → Link G I a b n

theorem RangeP.rev (p : RangeP G I a b l h) : RangeP G I b a l h :=
  fun _ hl hu => (p _ hl hu).rev

theorem RangeP.sub (p : RangeP G I a b l h) (s : I ⊆ J)
    (lo : l ≤ l') (hi : h' ≤ h) : RangeP G J a b l' h' :=
  fun _ hl hu => (p _ (lo.trans hl) (hu.trans hi)).mono s

theorem RangeP.merge {i j : ℕ} (p : RangeP G I a b l i) (q : RangeP G I a b j h)
    (over : j ≤ i + 1) : RangeP G I a b l h := by
  intro t ht hu
  by_cases hh : t ≤ i
  · exact p t ht hh
  · exact q t (by omega) hu

theorem RangeP.add [DecidableEq V] (p : RangeP G I a x l h) (q : RangeP G J x b l' h')
    (dis : Disjoint I J) (xi : x ∉ I) (xj : x ∉ J)
    (s : insert x (I ∪ J) ⊆ K) (ok : l ≤ h) (ok' : l' ≤ h') :
    RangeP G K a b (l+l') (h+h') := by
  intro n u v
  let i := min h (n-l')
  have a' : l ≤ i := by unfold i; omega
  have b' : i ≤ h := by unfold i; omega
  have c' : l' ≤ n-i := by unfold i; omega
  have d' : n-i ≤ h' := by unfold i; omega
  have t := ((p i a' b').join (q _ c' d') dis xi xj).mono s
  rwa [Nat.add_sub_of_le (by unfold i; omega : i ≤ n)] at t

theorem edge (e : G.Adj a b) : RangeP G ∅ a b 1 1 := by
  intro n u v
  exact ⟨[], by simpa using e, by simp, by simp, by simp; omega⟩

end EG
