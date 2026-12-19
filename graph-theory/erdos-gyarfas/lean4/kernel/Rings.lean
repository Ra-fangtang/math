import Dumbbell
open SimpleGraph
namespace EG.Voltage
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {I J K : Finset V} {x y : V} {L : ℕ}

/-- A block is the vertex set of one simple cycle of the prescribed length. -/
def Ring (G : SimpleGraph V) (I : Finset V) (L : ℕ) :=
  ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = L ∧ p.support.toFinset = I

omit [DecidableEq V] in
theorem support_chain (p : G.Walk x y) : p.support.IsChain G.Adj := by
  induction p with
  | nil => simp
  | @cons u v w e p ih =>
    rw [Walk.support_cons]
    cases p <;> simp only [Walk.support_nil,Walk.support_cons,List.isChain_cons_cons] at ih ⊢ <;>
      exact ⟨e,ih⟩

omit [DecidableEq V] in
theorem body (p : G.Walk x x) (h : p.IsCycle) :
    ∃ l, p.support = x :: (l ++ [x]) := by
  cases p with
  | nil => simp [Walk.isCycle_def] at h
  | @cons _ v _ e p =>
    have z := List.dropLast_append_getLast (Walk.support_ne_nil p)
    rw [Walk.getLast_support] at z
    exact ⟨p.support.dropLast, by rw [z,Walk.support_cons]⟩

theorem Ring.member (r : Ring G I L) : I.Nonempty := by
  obtain ⟨v,p,_,_,rfl⟩ := r
  exact ⟨v,List.mem_toFinset.mpr p.start_mem_support⟩

theorem Ring.atVertex (r : Ring G I L) (hx : x ∈ I) :
    Link G (I.erase x) x x L := by
  obtain ⟨v,p,cy,len,rfl⟩ := r
  have h := List.mem_toFinset.mp hx
  have c := cy.rotate h
  obtain ⟨l,e⟩ := body _ c
  have ch := support_chain (p.rotate x h)
  have nd := c.support_nodup
  have sz := (p.rotate x h).length_support
  have perm := p.support_rotate x h
  rw [e] at ch nd sz perm
  simp only [List.tail_cons,List.nodup_append] at nd
  refine ⟨l,ch,nd.1,?_,?_⟩
  · intro z hz
    refine Finset.mem_erase.mpr ⟨nd.2.2 _ hz _ (by simp),List.mem_toFinset.mpr ?_⟩
    exact List.mem_of_mem_tail (perm.mem_iff.mp (by simp [hz]))
  · simp only [List.length_cons,List.length_append,List.length_nil,
      Walk.length_rotate,len] at sz
    omega

/-- The long complementary arc to a two-edge path, with both ends in I. -/
theorem Ring.arc (r : Ring G I L) (four : 4 ≤ L) :
    ∃ (a b : V) (D : Finset V), a ∈ I ∧ b ∈ I ∧ a ≠ b ∧ D ⊆ I ∧
      a ∉ D ∧ b ∉ D ∧ Link G D a b (L-2) := by
  obtain ⟨b,hb⟩ := r.member
  obtain ⟨l,ch,nd,sub,sz⟩ := r.atVertex hb
  match l with
  | [] => simp at sz; omega
  | [_] => simp at sz; omega
  | _ :: a :: tail =>
    have ha := Finset.mem_erase.mp (sub a (by simp))
    obtain ⟨_,nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨ao,nd''⟩ := List.nodup_cons.mp nd'
    have incl : ∀ v ∈ tail, v ∈ I.erase b := fun v hv => sub v (by simp [hv])
    refine ⟨a,b,tail.toFinset,ha.2,hb,ha.1,?_,by simp [ao],?_,
      tail,(List.isChain_cons_cons.mp (List.isChain_cons_cons.mp ch).2).2,nd'',
      fun _ h => List.mem_toFinset.mpr h,?_⟩
    · intro v hv; exact Finset.mem_of_mem_erase (incl v (List.mem_toFinset.mp hv))
    · exact fun h => (Finset.mem_erase.mp (incl b (List.mem_toFinset.mp h))).1 rfl
    · simp only [List.length_cons] at sz; omega

theorem extend_arc {a b : V} {D : Finset V}
    (ax : G.Adj a x) (by' : G.Adj b y) (ha : a ∈ I) (hb : b ∈ I) (ne : a ≠ b)
    (sub : D ⊆ I) (ao : a ∉ D) (bo : b ∉ D) (arc : Link G D a b (L-2))
    (four : 4 ≤ L) : Link G I x y L := by
  have left := ((edge ax.symm) 1 le_rfl le_rfl).join arc (by simp) (by simp) ao
  have path := left.join ((edge by') 1 le_rfl le_rfl) (by simp)
    (by simp [Ne.symm ne,bo]) (by simp)
  rw [show 1+(L-2)+1=L by omega] at path
  apply path.mono
  intro v hv
  simp only [Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,false_or,or_false] at hv
  rcases hv with rfl|rfl|h
  · exact hb
  · exact ha
  · exact sub h

end EG.Voltage
