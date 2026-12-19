import Catalogue
open SimpleGraph
open scoped Classical
namespace EG.Pieces
variable {V : Type*} [DecidableEq V]

abbrev Edges (V : Type*) := Finset (Sym2 V)
def line (a b : V) : Edges V := {s(a,b)}

omit [DecidableEq V] in
theorem line_symm (a b : V) : line a b = line b a := by unfold line; rw [Sym2.eq_swap]

variable [Fintype V] {G : SimpleGraph V} {I J : Finset V} {x a b c : V}

/-- All ambient edges incident to I. The ambient graph may have edges between
the terminals. Such edges are never recorded until an endpoint is internal. -/
noncomputable def records (G : SimpleGraph V) (I : Finset V) : Edges V :=
  Finset.univ.filter fun e => ∃ u v, e = s(u,v) ∧ G.Adj u v ∧ (u ∈ I ∨ v ∈ I)

theorem mem_records : s(a,b) ∈ records G I ↔ G.Adj a b ∧ (a ∈ I ∨ b ∈ I) := by
  simp only [records,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨u,v,h,e,m⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨e,m⟩
    · exact ⟨e.symm,m.symm⟩
  · exact fun ⟨e,m⟩ => ⟨a,b,rfl,e,m⟩

theorem records_union (G : SimpleGraph V) (I J : Finset V) :
    records G (I ∪ J) = records G I ∪ records G J := by
  ext e
  induction e using Sym2.inductionOn with
  | mk u v =>
    simp only [Finset.mem_union,mem_records]
    tauto

theorem records_empty (G : SimpleGraph V) : records G ∅ = ∅ := by
  ext e
  induction e using Sym2.inductionOn with
  | mk u v => simp [mem_records]

noncomputable def incident (G : SimpleGraph V) (x a : V) : Edges V :=
  if G.Adj x a then line x a else ∅

omit [DecidableEq V] [Fintype V] in
theorem incident_yes (h : G.Adj x a) : incident G x a = line x a := by simp [incident,h]
omit [DecidableEq V] [Fintype V] in
theorem incident_no (h : ¬ G.Adj x a) : incident G x a = ∅ := by simp [incident,h]

theorem records_insert (f : Frame G (insert x I) a b c) :
    records G (insert x I) = records G I ∪ incident G x a ∪ incident G x b ∪ incident G x c := by
  have extedge : ∀ z, G.Adj x z → z ∉ I → {s(x,z)} ⊆
      records G I ∪ incident G x a ∪ incident G x b ∪ incident G x c := by
    intro z h hz
    have m : z ∈ bd G (insert x I) :=
      (mem_bd G).mpr ⟨by simp [h.ne.symm,hz],x,by simp,h.symm⟩
    rw [f.bd_eq] at m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl <;>
      simp [incident_yes h,line]
  have incl : ∀ z, incident G x z ⊆ records G (insert x I) := by
    intro z
    by_cases h : G.Adj x z
    · simp [incident_yes h,line,mem_records,h]
    · simp [incident_no h]
  have old : records G I ⊆ records G (insert x I) := by
    intro e
    induction e using Sym2.inductionOn with
    | mk u v =>
      simp only [mem_records,Finset.mem_insert]
      tauto
  refine Finset.Subset.antisymm ?_ (Finset.union_subset (Finset.union_subset
    (Finset.union_subset old (incl a)) (incl b)) (incl c))
  intro e
  induction e using Sym2.inductionOn with
  | mk u v =>
    intro h
    obtain ⟨adj,m⟩ := mem_records.mp h
    by_cases already : u ∈ I ∨ v ∈ I
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (mem_records.mpr ⟨adj,already⟩)))
    simp only [Finset.mem_insert] at m
    rcases m with (rfl|hu)|(rfl|hv)
    · exact extedge v adj (fun h => already (.inr h)) (by simp)
    · exact (already (.inl hu)).elim
    · rw [Sym2.eq_swap]
      exact extedge u adj.symm (fun h => already (.inl h)) (by simp)
    · exact (already (.inr hv)).elim

theorem records_whole {P : Finset V} (B : BoundaryProblem G I P) :
    s(a,b) ∈ records G I ↔ G.Adj a b := by
  rw [mem_records]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  have total : ∀ v, v ∈ I ∨ v ∈ P := by
    intro v
    rw [← Finset.mem_union,B.partition.2]
    exact Finset.mem_univ _
  rcases total a with ha|ha
  · exact .inl ha
  rcases total b with hb|hb
  · exact .inr hb
  exact (B.independent a ha b hb h).elim

end EG.Pieces
