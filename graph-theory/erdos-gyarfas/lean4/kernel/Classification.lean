import IsoNormalize
open SimpleGraph
open scoped Classical
namespace EG.Pieces
variable {V : Type*} [DecidableEq V]

variable [Fintype V] {G : SimpleGraph V} {I P : Finset V} {kind : Kind}
    {f : Nodes kind → V}

/-- Equality with the image of the standard edge set forces every vertex
to have a preimage. This uses both incidence of terminals and interior degrees. -/
theorem onto_of_records (B : BoundaryProblem G I P)
    (eq : records G I = (table kind).image (Sym2.map f)) : Function.Surjective f := by
  intro v
  have neighbor : ∃ w, G.Adj v w := by
    have total : v ∈ I ∪ P := by rw [B.partition.2]; exact Finset.mem_univ _
    rcases Finset.mem_union.mp total with h|h
    · exact (G.degree_pos_iff_exists_adj v).mp (lt_of_lt_of_le (by decide : 0 < 3) (B.degrees v h))
    · obtain ⟨w,_,e⟩ := B.incident v h
      exact ⟨w,e⟩
  obtain ⟨w,e⟩ := neighbor
  have m := (records_whole B).mpr e
  rw [eq] at m
  obtain ⟨z,_,r⟩ := Finset.mem_image.mp m
  induction z using Sym2.inductionOn with
  | mk u t =>
    rw [Sym2.map_mk,Sym2.eq_iff] at r
    rcases r with h|h
    · exact ⟨u,h.1⟩
    · exact ⟨t,h.2⟩

/-- Injectivity reflects membership in the image on unordered pairs,
including the case where the order of the two endpoints is reversed. -/
theorem reflect_adj (B : BoundaryProblem G I P)
    (eq : records G I = (table kind).image (Sym2.map f))
    (inj : Function.Injective f) (u v : Nodes kind) :
    G.Adj (f u) (f v) ↔ (specimen kind).graph.Adj u v := by
  rw [← records_whole B,eq,← table_iff]
  constructor
  · intro h
    obtain ⟨z,hz,e⟩ := Finset.mem_image.mp h
    suffices t : z = s(u,v) by rwa [← t]
    induction z using Sym2.inductionOn with
    | mk a b =>
      rw [Sym2.map_mk,Sym2.eq_iff] at e
      rw [Sym2.eq_iff]
      exact e.imp (fun h => ⟨inj h.1,inj h.2⟩) (fun h => ⟨inj h.1,inj h.2⟩)
  · intro h
    exact Finset.mem_image.mpr ⟨s(u,v),h,Sym2.map_mk f u v⟩

private theorem compl {S T : Finset V} (h : Disjoint S T ∧ S ∪ T = Finset.univ)
    (u : V) : u ∈ S ↔ u ∉ T := by
  constructor
  · exact fun hu => Finset.disjoint_left.mp h.1 hu
  · intro hu
    have all : u ∈ S ∪ T := by rw [h.2]; exact Finset.mem_univ _
    exact (Finset.mem_union.mp all).resolve_right hu

theorem iso_of_records (B : BoundaryProblem G I P) (sizeI : size kind = I.card)
    (sizeP : P.card = 3) (ports : ({f 0,f 1,f 2} : Finset V) = P)
    (eq : records G I = (table kind).image (Sym2.map f)) :
    ∃ e : G ≃g (specimen kind).graph, P.image e = {0,1,2} ∧
      I.image e = (specimen kind).inside.toFinset := by
  have card : Fintype.card (Nodes kind) = Fintype.card V := by
    rw [Fintype.card_fin,← Finset.card_univ,B.partition.2.symm,
      Finset.card_union_of_disjoint B.partition.1,sizeI,sizeP]
  have bij := (Fintype.bijective_iff_surjective_and_card f).mpr ⟨onto_of_records B eq,card⟩
  let g : (specimen kind).graph ≃g G :=
    ⟨Equiv.ofBijective f bij,fun {u v} => reflect_adj B eq bij.1 u v⟩
  have h : P.image g.symm = {0,1,2} := by
    have p : P = {g 0,g 1,g 2} := ports.symm
    rw [p]
    simp only [Finset.image_insert,Finset.image_singleton,RelIso.symm_apply_apply]
  refine ⟨g.symm,h,?_⟩
  have mem : ∀ (S : Finset V) (u : Nodes kind), u ∈ S.image g.symm ↔ g u ∈ S := by
    intro S u
    constructor
    · intro m
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp m
      rwa [RelIso.apply_symm_apply]
    · exact fun hu => Finset.mem_image.mpr ⟨g u,hu,g.symm_apply_apply u⟩
  ext u
  rw [mem,compl B.partition,compl (specimen kind).valid.partition,← h,mem]

/-- Exact terminal-preserving classification for width three. The graph on
the right is the concrete neighbor table of the chosen member of Kind. -/
theorem classification (B : BoundaryProblem G I P) (D : TreeDecomposition G)
    (r : D.Node) (width : ∀ t, (D.bag t).card ≤ 4) (contains : P ⊆ D.bag r)
    (free : ¬ Hit G) :
    ∃ kind : Kind, ∃ e : G ≃g (specimen kind).graph,
      P.image e = {0,1,2} ∧ I.image e = (specimen kind).inside.toFinset := by
  obtain ⟨exactI,boundary⟩ := reduce_local D r width (closed_exact free) B contains
  have sizeP : P.card = 3 := boundary ▸ exactI.good.card
  obtain ⟨a,b,c,s,p,l⟩ := exactI
  obtain ⟨k,sz,f,h,eq⟩ := l.draw p.ok
  exact ⟨k,iso_of_records B (sz.trans p.toModel.size.symm) sizeP
    (h.trans (p.toFrame.bd_eq.symm.trans boundary)) eq⟩


instance : Fintype Kind :=
  Fintype.ofList [.s,.t,.u,.x100,.x110,.x111,
    .y000,.y010,.y011,.y100,.y110,.y111,.z000,.z010,.z011,.z100,.z110,.z111]
    (by intro k; cases k <;> decide)

theorem card_kind : Fintype.card Kind = 18 := by decide +kernel

/-- Expanded statement, with a pointwise test for terminal membership and
both directions of adjacency stated explicitly. -/
theorem classification_explicit
    (partition : Disjoint I P ∧ I ∪ P = Finset.univ)
    (connected : (G.induce (I : Set V)).Connected)
    (degrees : ∀ v ∈ I, 3 ≤ G.degree v)
    (independent : ∀ u ∈ P, ∀ v ∈ P, ¬ G.Adj u v)
    (incidentP : ∀ u ∈ P, ∃ v ∈ I, G.Adj u v)
    (D : TreeDecomposition G) (r : D.Node)
    (width : ∀ t, (D.bag t).card ≤ 4) (contains : P ⊆ D.bag r)
    (no4 : ¬ HasSimpleCycleOfLen G 4) (no8 : ¬ HasSimpleCycleOfLen G 8)
    (no16 : ¬ HasSimpleCycleOfLen G 16) :
    ∃ kind : Kind, ∃ e : G ≃g (specimen kind).graph,
      P.image e = {0,1,2} ∧ I.image e = (specimen kind).inside.toFinset ∧
      (∀ v, v ∈ P ↔ e v ∈ ({0,1,2} : Finset (Nodes kind))) ∧
      (∀ u v, G.Adj u v ↔ (specimen kind).graph.Adj (e u) (e v)) := by
  have B : BoundaryProblem G I P := ⟨partition,connected,degrees,independent,incidentP⟩
  obtain ⟨k,e,hp,hi⟩ := classification B D r width contains
    (fun h => h.elim no4 (fun h' => h'.elim no8 no16))
  refine ⟨k,e,hp,hi,?_,fun _ _ => e.map_adj_iff.symm⟩
  intro v
  rw [← hp]
  refine ⟨Finset.mem_image_of_mem e,?_⟩
  intro hv
  obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hv
  exact e.injective he ▸ hw

end EG.Pieces
