import Sharp3Distance

open SimpleGraph EG.Cert
open scoped Classical

namespace Sharp3

/-- The external matching has no edge in a cycle shorter than 12.
Within a Z, crossing the two Y pieces costs at least 9. -/
theorem inside {a : V} {p : sharp3.Walk a a} (cy : p.IsCycle) (short : p.length ≤ 8) :
    Stays yBlock p :=
  keep_yBlock cy (keep_zBlock cy (fun _ _ _ => rfl) (by omega)) short

theorem no4 : ¬ HasSimpleCycleOfLen sharp3 4 := by
  rintro ⟨_,p,cy,l⟩
  have h := bound_triangle cy (keep_triangle cy (inside cy (by omega)) l.le)
  omega

theorem no8 : ¬ HasSimpleCycleOfLen sharp3 8 := by
  rintro ⟨_,p,cy,l⟩
  have h := bound_yBlock cy (inside cy l.le)
  omega

end Sharp3

theorem sharp3_verified :
    (∀ v, sharp3.degree v = 3) ∧ sharp3.Connected ∧ HasTreewidthLe sharp3 3 ∧
    ¬ HasSimpleCycleOfLen sharp3 4 ∧ ¬ HasSimpleCycleOfLen sharp3 8 ∧
    HasSimpleCycleOfLen sharp3 16 :=
  ⟨Sharp3.cubic, Sharp3.conn, Sharp3.tw, Sharp3.no4, Sharp3.no8, Sharp3.witness⟩

