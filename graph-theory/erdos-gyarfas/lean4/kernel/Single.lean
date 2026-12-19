import Children
open SimpleGraph
open scoped Classical
namespace EG
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {I J K W : Finset V} {x a b c : V} {s t r : Row}

omit [Fintype V] in
theorem middle (ha : G.Adj a x) (hb : G.Adj b x) : RangeP G {x} a b 2 2 := by
  exact (edge ha).add (edge hb.symm) (by simp) (by simp) (by simp)
    (by simp) le_rfl le_rfl

omit [Fintype V] in
theorem cleanBoth {p : Band} (h : p.clean = p.hi)
    (u : RangeP G I a b p.lo p.hi) : Paths G I a b c p :=
  ⟨u.sub (Finset.subset_insert ..) le_rfl le_rfl,by rw [h]; exact u⟩

theorem Stage.base (f : Stage G ∅ x) : Good G (insert x ∅) := by
  have H : bd G (insert x ∅) = G.neighborFinset x := by
    ext v
    rw [mem_bd,mem_neighborFinset]
    simp only [Finset.mem_insert,Finset.notMem_empty,or_false,exists_eq_left]
    exact ⟨fun h => h.2.symm,fun e => ⟨Ne.symm e.ne,e.symm⟩⟩
  have sz : (bd G (insert x ∅)).card = 3 :=
    le_antisymm f.cap (by rw [H,G.card_neighborFinset_eq_degree]; exact f.deg)
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := Finset.card_eq_three.mp sz
  have h : ∀ u ∈ ({a,b,c} : Finset V), G.Adj u x := by
    rw [← eq,H]; intro u hu; rw [mem_neighborFinset] at hu; exact hu.symm
  have A := h a (by simp)
  have B := h b (by simp)
  have C := h c (by simp)
  refine ⟨a,b,c,S,⟨ab,ac,bc,eq⟩,.star,?_,?_,?_,?_,?_,?_,by simp [S]⟩
  · rw [load_add _ A (by simp)]; simp [load,S]
  · rw [load_add _ B (by simp)]; simp [load,S]
  · rw [load_add _ C (by simp)]; simp [load,S]
  · exact cleanBoth rfl (middle A B)
  · exact cleanBoth rfl (middle A C)
  · exact cleanBoth rfl (middle B C)

omit [Fintype V] in
theorem makeT (m : Model G W x a b S) (xi : x ∉ W) (ai : a ∉ W)
    (ea : G.Adj x a) (nb : ¬ G.Adj x b) (ec : G.Adj x c) (z : load G W c = 0) :
    Model G (insert x W) a b c Ta := by
  have A : RangeP G W a b 2 2 := m.bc.clean
  have B : RangeP G W x b 2 2 := m.ac.clean
  have C : RangeP G W a x 2 2 := m.ab.clean.rev
  have ab : RangeP G (insert x W) a b 3 3 := by rjoin (edge ea.symm) then B
  have ac : RangeP G (insert x W) a c 3 3 := by rjoin C then (edge ec)
  have bc : RangeP G (insert x W) b c 3 3 := by rjoin (B.rev) then (edge ec)
  have axc := middle ea.symm ec.symm
  have bc' : RangeP G (insert a (insert x W)) b c 4 4 := by
    have := Ne.symm ea.ne
    rjoin (A.rev) then axc
  refine ⟨?_,?_,?_,cleanBoth rfl ?_,cleanBoth rfl ?_,?_,
    by rw [Finset.card_insert_of_notMem xi,m.size]; rfl⟩
  · rw [load_add _ ea.symm xi,m.db]; rfl
  · rw [load_skip _ (fun e => nb (Adj.symm e)),m.dc]; rfl
  · rw [load_add _ ec.symm xi,z]; rfl
  · exact (A.sub (Finset.subset_insert ..) le_rfl le_rfl).merge ab le_rfl
  · exact (axc.sub (by simp) le_rfl le_rfl).merge ac le_rfl
  · exact ⟨(bc.sub (Finset.subset_insert ..) le_rfl le_rfl).merge bc' le_rfl,bc⟩

theorem Stage.noBoth (f : Stage G W x) (F : Frame G W x a b)
    (m : Model G W x a b S) (ea : G.Adj x a) (eb : G.Adj x b) : False := by
  have := (ranges_clear f.free m.bc.clean (middle ea.symm eb.symm)
    (by simp [f.fresh]) F.swap.out (by simp [Ne.symm F.ab])
    F.flip.swap.out (by simp [Ne.symm F.ac]) F.bc le_rfl le_rfl).1
  exact (by decide : ¬(2+2 < 4 ∨ 4 < 2+2)) this

theorem Stage.block (f : Stage G W x) (F : Frame G W x a b)
    (m : Model G W x a b s) (o : OK s ∨ s = X 0 0 0) (ea : G.Adj x a) : s = S := by
  rcases o with o|rfl
  · exact (Port.mk F m o).noEdge f.free ea
  · have h := (edge_block f.free m.ab.full (by simp [F.ac,F.out])
      (by simp [F.bc,F.swap.out]) ea (by decide)).1
    exact (by decide : ¬(6+1 < 4 ∨ 4 < 2+1)) h |>.elim

theorem Stage.remain (_f : Stage G W x) (F : Frame G W x a b) :
    a ∈ bd G (insert x W) := by
  have h : a ∈ bd G W := by rw [F.bd_eq]; simp
  obtain ⟨ha,u,hu,e⟩ := (mem_bd G).mp h
  exact (mem_bd G).mpr ⟨by simp [Ne.symm F.ab,ha],u,Finset.mem_insert_of_mem hu,e⟩

omit [Fintype V] in
theorem load_insert (I : Finset V) (G : SimpleGraph V) (x a : V) (ha : a ∉ I) :
    load G (insert a I) x = load G I x + if G.Adj x a then 1 else 0 := by
  by_cases h : G.Adj x a
  · rw [load_add _ h ha,ite_eq_left h]
  · rw [load_skip _ h,ite_eq_right h, Nat.add_zero]

theorem Stage.count (f : Stage G W x) (F : Frame G (insert x W) a b c) :
    3 ≤ load G W x + (((if G.Adj x c then 1 else 0) + (if G.Adj x b then 1 else 0))
      + (if G.Adj x a then 1 else 0)) := by
  have h := split_degree W f.deg
  rw [F.bd_eq,load_insert _ _ _ _ (by simp [F.ab,F.ac]),
    load_insert _ _ _ _ (by simp [F.bc])] at h
  have one : load G {c} x = if G.Adj x c then 1 else 0 := by
    simpa [show load G ∅ x = 0 by simp [load]] using load_insert ∅ G x c (by simp)
  rwa [one] at h

theorem Stage.oriented (f : Stage G W x) (F : Frame G W x a b)
    (m : Model G W x a b s) (o : OK s ∨ s = X 0 0 0) (nb : ¬ G.Adj x b) :
    Good G (insert x W) := by
  have maxd : s.d ≤ 2 := by
    rcases o with h|rfl
    · exact h.bounds.2.2.2.1
    · decide
  have get : ∃ c ∈ bd G (insert x W), a ≠ c ∧ b ≠ c := by
    by_contra no
    have sub : bd G (insert x W) ⊆ ({a,b} : Finset V) := by
      intro c hc
      by_contra bad
      exact no ⟨c,hc,fun h => bad (by simp [h]),fun h => bad (by simp [h])⟩
    have bound : load G (bd G (insert x W)) x ≤ load G {a,b} x :=
      Finset.card_le_card (fun _ h => Finset.mem_filter.mpr ⟨sub (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩)
    rw [load_insert _ _ _ _ (by simp [F.bc])] at bound
    have n : load G {b} x = 0 := by
      simpa [show load G ∅ x = 0 by simp [load]] using load_skip ∅ nb
    have d := split_degree W f.deg
    rw [m.da] at d
    by_cases ea : G.Adj x a
    · rw [ite_eq_left ea,n] at bound
      have e : s.d = 1 := by rw [f.block F m o ea]; rfl
      omega
    · rw [ite_eq_right ea,n] at bound
      omega
  obtain ⟨c,hc,ac,bc⟩ := get
  have P := f.frame (f.remain F) (f.remain F.flip) hc F.bc ac bc
  have z : load G W c = 0 := by
    apply load_zero (fun h => P.flip.swap.out (Finset.mem_insert_of_mem h))
    rw [F.bd_eq]
    simp [Ne.symm ac,Ne.symm bc,Ne.symm (show x ≠ c from
      fun e => ((mem_bd G).mp hc).1 (by simp [e]))]
  have d := f.count P
  rw [m.da,ite_eq_right nb] at d
  by_cases ea : G.Adj x a
  · have h := f.block F m o ea
    subst s
    rw [ite_eq_left ea] at d
    have ec : G.Adj x c := by
      by_contra nc
      rw [ite_eq_right nc] at d
      exact (by decide : ¬(3 ≤ S.d + (0 + 0 + 1))) d
    exact ⟨_,_,_,_,P,.ta,makeT m f.fresh F.swap.out ea nb ec z⟩
  · rw [ite_eq_right ea] at d
    have ec : G.Adj x c := by by_contra nc; rw [ite_eq_right nc] at d; omega
    rw [ite_eq_left ec] at d
    obtain ⟨t,ot,h⟩ := raise_ok o (by omega)
    exact ⟨_,_,_,t,P.flip.swap,ot,(raiseModel ec.symm f.fresh F.ab F.ac ea nb z m o).relax h⟩

theorem Stage.one (f : Stage G W x) (F : Frame G W x a b)
    (m : Model G W x a b s) (o : OK s ∨ s = X 0 0 0) : Good G (insert x W) := by
  by_cases eb : G.Adj x b
  · have ofl : OK s.flip ∨ s.flip = X 0 0 0 := by
      rcases o with h|rfl
      · exact .inl h.flip
      · exact .inr rfl
    refine f.oriented F.flip m.flip ofl ?_
    have h := f.block F.flip m.flip ofl eb
    exact fun ea => f.noBoth F.flip (h ▸ m.flip) eb ea
  · exact f.oriented F m o eb
end EG
