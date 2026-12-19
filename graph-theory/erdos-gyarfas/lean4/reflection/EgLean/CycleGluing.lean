import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

namespace EgLean

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- `G` contains a simple cycle of exact edge-length `L`. -/
def HasCycleLen (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = L

/-- `G` contains a simple cycle of length 4, 8, or 16. -/
def HasDyadic3 (G : SimpleGraph V) : Prop :=
  HasCycleLen G 4 ∨ HasCycleLen G 8 ∨ HasCycleLen G 16

/-- A simple path from `u` to `v` of length `L` whose *interior* vertices lie in `I`. -/
def HasInteriorPath (G : SimpleGraph V) (u v : V) (L : ℕ) (I : Set V) : Prop :=
  ∃ p : G.Walk u v, p.IsPath ∧ p.length = L ∧
    ∀ w ∈ p.support, w = u ∨ w = v ∨ w ∈ I

lemma mem_support_of_mem_edges {u v a b : V} {p : G.Walk u v}
    (he : s(a, b) ∈ p.edges) : a ∈ p.support ∧ b ∈ p.support := by
  induction p with
  | nil => simp at he
  | @cons x y z hxy q ih =>
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with heq | hmem
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Walk.start_mem_support _, List.mem_cons_of_mem _ (Walk.start_mem_support _)⟩
      · exact ⟨List.mem_cons_of_mem _ (Walk.start_mem_support _), Walk.start_mem_support _⟩
    · obtain ⟨ha, hb⟩ := ih hmem
      exact ⟨List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb⟩

/-- If a simple path `p` from `u` to `v` contains the edge `s(u, v)`, then `p.length = 1`. -/
lemma length_eq_one_of_edge_ends {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (he : s(u, v) ∈ p.edges) : p.length = 1 := by
  cases p with
  | nil => simp at he
  | @cons x y z hxy q =>
    have hnodup : (u :: q.support).Nodup := by
      simpa [Walk.isPath_def, Walk.support_cons] using hp
    have hu_not_q : u ∉ q.support := (List.nodup_cons.mp hnodup).1
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with heq | hmem
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · cases q with
        | nil => rfl
        | cons _ q' =>
          have hv_not_q' : v ∉ q'.support :=
            (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
          exact absurd (Walk.end_mem_support q') hv_not_q'
      · exact absurd rfl hxy.ne
    · exact absurd (mem_support_of_mem_edges hmem).1 hu_not_q

/-- Gluing two internally disjoint simple `u-v` paths of total length `≥ 3` produces
    a simple cycle of length `p.length + q.length`. -/
theorem isCycle_append_reverse {u v : V} (p q : G.Walk u v)
    (hp : p.IsPath) (hq : q.IsPath)
    (hplen : 1 ≤ p.length) (hqlen : 1 ≤ q.length) (hsum : 3 ≤ p.length + q.length)
    (hdisj : ∀ w, w ∈ p.support → w ∈ q.support → w = u ∨ w = v) :
    (p.append q.reverse).IsCycle := by
  rw [Walk.isCycle_def]
  have hp_nodup : p.support.Nodup := (Walk.isPath_def p).mp hp
  have hq_nodup : q.support.Nodup := (Walk.isPath_def q).mp hq
  have hqr_nodup : q.reverse.support.Nodup := by
    rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hq_nodup
  -- 1. IsTrail
  have htrail : (p.append q.reverse).IsTrail := by
    rw [Walk.isTrail_def, Walk.edges_append, Walk.edges_reverse]
    refine List.nodup_append.mpr
      ⟨hp.isTrail.edges_nodup, List.nodup_reverse.mpr hq.isTrail.edges_nodup, ?_⟩
    intro e hep e' heq he_eq_e'
    subst he_eq_e'
    rw [List.mem_reverse] at heq
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨ha1, hb1⟩ := mem_support_of_mem_edges hep
      obtain ⟨ha2, hb2⟩ := mem_support_of_mem_edges heq
      have ha := hdisj a ha1 ha2
      have hb := hdisj b hb1 hb2
      have hab : a ≠ b := G.ne_of_adj (p.adj_of_mem_edges hep)
      have he_eq : s(a, b) = s(u, v) := by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hab
      rw [he_eq] at hep heq
      have hp1 := length_eq_one_of_edge_ends hp hep
      have hq1 := length_eq_one_of_edge_ends hq heq
      omega
  -- 2. Non-nil
  have hne_nil : p.append q.reverse ≠ Walk.nil := by
    intro h
    have hlen : (p.append q.reverse).length = 0 := by rw [h]; rfl
    rw [Walk.length_append, Walk.length_reverse] at hlen
    omega
  -- 3. support.tail.Nodup
  have htail_nodup : (p.append q.reverse).support.tail.Nodup := by
    cases p with
    | nil => simp at hplen
    | @cons _ y _ hxy p' =>
      cases q_rev : q.reverse with
      | nil =>
        have : q.reverse.length = 0 := by rw [q_rev]; rfl
        rw [Walk.length_reverse] at this
        omega
      | @cons _ z _ hvz q' =>
        have hsupp_eq : ((Walk.cons hxy p').append (Walk.cons hvz q')).support.tail =
            p'.support ++ q'.support := by
          rw [Walk.support_append, Walk.support_cons, Walk.support_cons]
          simp
        rw [hsupp_eq]
        have hp_c : (u :: p'.support).Nodup := by simpa [Walk.support_cons] using hp_nodup
        have hqr_c : (v :: q'.support).Nodup := by
          have : q.reverse.support = v :: q'.support := by rw [q_rev, Walk.support_cons]
          rwa [← this]
        refine List.nodup_append.mpr
          ⟨(List.nodup_cons.mp hp_c).2, (List.nodup_cons.mp hqr_c).2, ?_⟩
        intro w hwp w' hwq hww'
        subst hww'
        have hwp_full : w ∈ (Walk.cons hxy p').support := List.mem_cons_of_mem _ hwp
        have hwq_rev : w ∈ q.reverse.support := by
          rw [q_rev, Walk.support_cons]; exact List.mem_cons_of_mem _ hwq
        have hwq_full : w ∈ q.support := by
          rwa [Walk.support_reverse, List.mem_reverse] at hwq_rev
        rcases hdisj w hwp_full hwq_full with rfl | rfl
        · exact (List.nodup_cons.mp hp_c).1 hwp
        · exact (List.nodup_cons.mp hqr_c).1 hwq
  exact ⟨htrail, hne_nil, htail_nodup⟩

/-- Two internally disjoint `u-v` paths of lengths `a, b` with `1 ≤ a`, `1 ≤ b`, `3 ≤ a + b`
    yield `HasCycleLen G (a + b)`. -/
theorem hasCycleLen_of_two_paths {u v : V} {a b : ℕ} {I₁ I₂ : Set V}
    (h1 : HasInteriorPath G u v a I₁) (h2 : HasInteriorPath G u v b I₂)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hsum : 3 ≤ a + b)
    (hdisj : Disjoint I₁ I₂) :
    HasCycleLen G (a + b) := by
  rcases h1 with ⟨p, hp, rfl, hpI⟩
  rcases h2 with ⟨q, hq, rfl, hqI⟩
  refine ⟨u, p.append q.reverse, isCycle_append_reverse p q hp hq ha hb hsum ?_, ?_⟩
  · intro w hwp hwq
    rcases hpI w hwp with rfl | rfl | hw1
    · left; rfl
    · right; rfl
    · rcases hqI w hwq with rfl | rfl | hw2
      · left; rfl
      · right; rfl
      · exact absurd hw2 (Set.disjoint_left.mp hdisj hw1)
  · rw [Walk.length_append, Walk.length_reverse]

/-- Adding a direct edge `G.Adj u v` to a simple `u-v` path of length `L ≥ 2` yields a cycle of length `L + 1`. -/
theorem hasCycleLen_of_edge_and_path {u v : V} {L : ℕ}
    (hadj : G.Adj u v) (p : G.Walk u v) (hp : p.IsPath) (hL : p.length = L) (hge : 2 ≤ L) :
    HasCycleLen G (L + 1) := by
  let q : G.Walk u v := Walk.cons hadj Walk.nil
  have hq : q.IsPath := by
    rw [Walk.isPath_def]
    simp [q, hadj.ne]
  refine ⟨u, p.append q.reverse,
    isCycle_append_reverse p q hp hq (by omega) (by simp [q]) (by simp [q, hL]; omega) ?_, ?_⟩
  · intro w _ hwq
    simp [q] at hwq
    exact hwq
  · simp [q, hL]

/-- Gluing two paths `u -> v` and `v -> w` meeting only at `v` yields a simple path `u -> w`. -/
theorem isPath_append_of_disjoint {u v w : V} (p : G.Walk u v) (q : G.Walk v w)
    (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : ∀ x, x ∈ p.support → x ∈ q.support → x = v) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append]
  have hp_nodup : p.support.Nodup := (Walk.isPath_def p).mp hp
  have hq_nodup : q.support.Nodup := (Walk.isPath_def q).mp hq
  cases q with
  | nil => simpa using hp_nodup
  | @cons _ z _ hvz q' =>
    have hq_c : (v :: q'.support).Nodup := by simpa [Walk.support_cons] using hq_nodup
    simp only [Walk.support_cons, List.tail_cons]
    refine List.nodup_append.mpr ⟨hp_nodup, (List.nodup_cons.mp hq_c).2, ?_⟩
    intro x hxp x' hxq hxx'
    subst hxx'
    have hxq_full : x ∈ (Walk.cons hvz q').support := List.mem_cons_of_mem _ hxq
    have hxv : x = v := hdisj x hxp hxq_full
    subst hxv
    exact (List.nodup_cons.mp hq_c).1 hxq

/-- Gluing three simple paths around distinct vertices `a, b, c` with pairwise disjoint interiors
    (and avoiding the opposite vertex) yields a simple cycle of length `l1 + l2 + l3`. -/
theorem hasCycleLen_of_three_paths {a b c : V} {l1 l2 l3 : ℕ}
    {I1 I2 I3 : Set V}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (h1 : HasInteriorPath G a b l1 I1)
    (h2 : HasInteriorPath G b c l2 I2)
    (h3 : HasInteriorPath G c a l3 I3)
    (hl1 : 1 ≤ l1) (hl2 : 1 ≤ l2) (hl3 : 1 ≤ l3)
    (hd12 : Disjoint I1 I2) (hd23 : Disjoint I2 I3) (hd31 : Disjoint I3 I1)
    (hc1 : c ∉ I1) (ha2 : a ∉ I2) (hb3 : b ∉ I3) :
    HasCycleLen G (l1 + l2 + l3) := by
  rcases h1 with ⟨p1, hp1, rfl, hI1⟩
  rcases h2 with ⟨p2, hp2, rfl, hI2⟩
  rcases h3 with ⟨p3, hp3, rfl, hI3⟩
  have hp12 : (p1.append p2).IsPath := by
    refine isPath_append_of_disjoint p1 p2 hp1 hp2 ?_
    intro x hx1 hx2
    rcases hI1 x hx1 with hxa | hxb | h1x
    · subst hxa
      rcases hI2 x hx2 with h | h | h
      · exact absurd h hab
      · exact absurd h.symm hca
      · exact absurd h ha2
    · exact hxb
    · rcases hI2 x hx2 with hxb | hxc | h2x
      · exact hxb
      · subst hxc; exact absurd h1x hc1
      · exact absurd h2x (Set.disjoint_left.mp hd12 h1x)
  have hp3r : p3.reverse.IsPath := by
    rw [Walk.isPath_def, Walk.support_reverse]
    exact List.nodup_reverse.mpr ((Walk.isPath_def p3).mp hp3)
  have hcyc : ((p1.append p2).append p3.reverse.reverse).IsCycle := by
    refine isCycle_append_reverse (p1.append p2) p3.reverse hp12 hp3r
      (by rw [Walk.length_append]; omega)
      (by rw [Walk.length_reverse]; exact hl3)
      (by rw [Walk.length_append, Walk.length_reverse]; omega)
      ?_
    intro x hx12 hx3r
    rw [Walk.support_reverse, List.mem_reverse] at hx3r
    rw [Walk.support_append, List.mem_append] at hx12
    rcases hx12 with hx1 | hx2t
    · rcases hI1 x hx1 with hxa | hxb | h1x
      · left; exact hxa
      · subst hxb
        rcases hI3 x hx3r with h | h | h
        · exact absurd h hbc
        · exact absurd h.symm hab
        · exact absurd h hb3
      · rcases hI3 x hx3r with hxc | hxa | h3x
        · subst hxc; exact absurd h1x hc1
        · left; exact hxa
        · exact absurd h1x (Set.disjoint_left.mp hd31 h3x)
    · have hx2 : x ∈ p2.support := List.mem_of_mem_tail hx2t
      rcases hI2 x hx2 with hxb | hxc | h2x
      · subst hxb
        rcases hI3 x hx3r with h | h | h
        · exact absurd h hbc
        · exact absurd h.symm hab
        · exact absurd h hb3
      · right; exact hxc
      · rcases hI3 x hx3r with hxc | hxa | h3x
        · right; exact hxc
        · subst hxa; exact absurd h2x ha2
        · exact absurd h3x (Set.disjoint_left.mp hd23 h2x)
  refine ⟨a, (p1.append p2).append p3, ?_, ?_⟩
  · simpa [Walk.reverse_reverse] using hcyc
  · rw [Walk.length_append, Walk.length_append]

end EgLean
