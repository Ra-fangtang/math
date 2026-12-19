import Width3Pieces
import Certificate

open SimpleGraph
namespace EG.Pieces

section Paths
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {nb : V → List V} {a b c : V} {I : List V} {i h m : ℕ}

/-- One witness per length. Up to m, the third terminal is disallowed. -/
def routes (nb : V → List V) (I : List V) (a b c : V) (h m : ℕ) :
    ℕ → List (List V) → Bool
  | i, [] => decide (i = h+1)
  | i, L::ls =>
    decide ((a :: (L ++ [b])).IsChain (fun x y => y ∈ nb x)) &&
    decide L.Nodup && decide (∀ z ∈ L, z ∈ I ∨ (m < i ∧ z = c)) &&
    decide (L.length + 1 = i) && routes nb I a b c h m (i+1) ls

theorem sound (adj : ∀ u v, G.Adj u v ↔ v ∈ nb u)
    {ls} (pass : routes nb I a b c h m i ls = true)
    (n : ℕ) (low : i ≤ n) (high : n ≤ h) :
    Link G (insert c I.toFinset) a b n ∧ (n ≤ m → Link G I.toFinset a b n) := by
  induction ls generalizing i with
  | nil =>
    simp [routes] at pass
    omega
  | cons L ls ih =>
    simp only [routes,Bool.and_eq_true,decide_eq_true_eq] at pass
    obtain ⟨⟨⟨⟨ch,nd⟩,allowed⟩,len⟩,rest⟩ := pass
    by_cases eq : i = n
    · rw [eq] at len allowed
      have path : (a :: (L ++ [b])).IsChain G.Adj :=
        ch.imp (fun {x y} e => (adj x y).mpr e)
      refine ⟨⟨L,path,nd,?_,len⟩,fun sm => ⟨L,path,nd,?_,len⟩⟩
      · intro v hv
        rw [Finset.mem_insert,List.mem_toFinset]
        exact (allowed v hv).elim Or.inr (fun t => .inl t.2)
      · intro v hv
        exact List.mem_toFinset.mpr ((allowed v hv).resolve_right (fun t => (not_lt.mpr sm) t.1))
    · exact ih rest (by omega)

def test (nb : V → List V) (I : List V) (a b c : V) (p : Band) (ls : List (List V)) :=
  decide (p.clean ≤ p.hi) && routes nb I a b c p.hi p.clean p.lo ls

theorem toPaths (adj : ∀ u v, G.Adj u v ↔ v ∈ nb u) {p : Band} {ls}
    (pass : test nb I a b c p ls = true) : Paths G I.toFinset a b c p := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at pass
  exact ⟨fun n l u => (sound adj pass.2 n l u).1,
    fun n l u => (sound adj pass.2 n l (u.trans pass.1)).2 u⟩

open scoped Classical in
theorem loads (adj : ∀ u v, G.Adj u v ↔ v ∈ nb u) (I : List V) (a : V) :
    load G I.toFinset a = (I.toFinset.filter (fun v => v ∈ nb a)).card := by
  unfold load
  congr 1
  ext v
  simp [adj]
end Paths

/-- The terminal labels are 0,1,2. Extra leaves keep the original terminal
label, while the former terminal is given a new interior label. -/
structure Concrete (n : ℕ) (s : Row) where
  nb : Fin (n+3) → List (Fin (n+3))
  inside : List (Fin (n+3))
  ab : List (List (Fin (n+3)))
  ac : List (List (Fin (n+3)))
  bc : List (List (Fin (n+3)))
  recip : ∀ u, ∀ v ∈ nb u, u ∈ nb v
  loop : ∀ u, u ∉ nb u
  partition : ∀ u, u ∈ inside ↔ 3 ≤ u.val
  terms : ∀ u, u.val < 3 → (nb u).length > 0 ∧ ∀ v ∈ nb u, 3 ≤ v.val
  deg : ∀ u ∈ inside, (nb u).Nodup ∧ (nb u).length = 3
  first : 3 ∈ inside
  step : ∀ u ∈ inside, u ≠ 3 → ∃ v ∈ nb u, v ∈ inside ∧ inside.idxOf v < inside.idxOf u
  size : inside.toFinset.card = s.n
  da : (inside.toFinset.filter (fun v => v ∈ nb 0)).card = s.d
  db : (inside.toFinset.filter (fun v => v ∈ nb 1)).card = s.e
  dc : (inside.toFinset.filter (fun v => v ∈ nb 2)).card = s.f
  checkAB : test nb inside 0 1 2 s.ab ab = true
  checkAC : test nb inside 0 2 1 s.ac ac = true
  checkBC : test nb inside 1 2 0 s.bc bc = true

variable {n : ℕ} {s : Row}
def Concrete.graph (C : Concrete n s) := Cert.graph C.nb C.recip C.loop
theorem Concrete.model (C : Concrete n s) :
    Model C.graph C.inside.toFinset 0 1 2 s := by
  have adj : ∀ u v, C.graph.Adj u v ↔ v ∈ C.nb u := fun _ _ => Iff.rfl
  exact ⟨(loads adj ..).trans C.da,(loads adj ..).trans C.db,(loads adj ..).trans C.dc,
    toPaths adj C.checkAB,toPaths adj C.checkAC,toPaths adj C.checkBC,C.size⟩

open scoped Classical

theorem terminal {u : Fin (n+3)} : u ∈ ({0,1,2} : Finset (Fin (n+3))) ↔ u.val < 3 := by
  have a : (0 : Fin (n+3)).val = 0 := rfl
  have b : (1 : Fin (n+3)).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < n+3)
  have c : (2 : Fin (n+3)).val = 2 := Nat.mod_eq_of_lt (by omega : 2 < n+3)
  simp only [Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,a,b,c]
  omega

theorem Concrete.valid (C : Concrete n s) :
    BoundaryProblem C.graph C.inside.toFinset {0,1,2} := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · exact Finset.disjoint_left.mpr fun u hv hp =>
      (not_lt.mpr ((C.partition u).mp (List.mem_toFinset.mp hv))) (terminal.mp hp)
  · ext v
    simp only [Finset.mem_union,List.mem_toFinset,C.partition,terminal,Finset.mem_univ,iff_true]
    omega
  · apply Cert.connected ⟨3,List.mem_toFinset.mpr C.first⟩ (fun v => C.inside.idxOf v.val)
    intro u ne
    obtain ⟨v,edge,hv,lt⟩ := C.step u.val (List.mem_toFinset.mp u.property)
      (fun e => ne (Subtype.ext e))
    exact ⟨⟨v,List.mem_toFinset.mpr hv⟩,edge,lt⟩
  · intro u hu
    obtain ⟨nd,l⟩ := C.deg u (List.mem_toFinset.mp hu)
    have eq : C.graph.neighborFinset u = (C.nb u).toFinset := by
      ext v
      rw [mem_neighborFinset,List.mem_toFinset]
      rfl
    rw [← card_neighborFinset_eq_degree,eq,List.toFinset_card_of_nodup nd,l]
  · intro u hu v hv adj
    exact (not_lt.mpr ((C.terms u (terminal.mp hu)).2 v adj)) (terminal.mp hv)
  · intro u hu
    obtain ⟨len,mem⟩ := C.terms u (terminal.mp hu)
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos len)
    exact ⟨v,List.mem_toFinset.mpr ((C.partition v).mpr (mem _ hv)),hv⟩

theorem Concrete.frame (C : Concrete n s) : Frame C.graph C.inside.toFinset 0 1 2 := by
  have b : (1 : Fin (n+3)).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < n+3)
  have c : (2 : Fin (n+3)).val = 2 := Nat.mod_eq_of_lt (by omega : 2 < n+3)
  refine ⟨by rw [Ne,Fin.ext_iff,b]; simp,by rw [Ne,Fin.ext_iff,c]; simp,
    by rw [Ne,Fin.ext_iff,b,c]; decide,?_⟩
  ext u
  rw [mem_bd]
  constructor
  · intro e
    exact terminal.mpr (Nat.lt_of_not_ge fun h =>
      e.1 (List.mem_toFinset.mpr ((C.partition u).mpr h)))
  · intro hu
    exact ⟨fun h => Finset.disjoint_left.mp C.valid.partition.1 h hu,C.valid.incident u hu⟩
end EG.Pieces
