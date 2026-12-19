import Sharp4Distance
import Width3Main
open SimpleGraph EG.Cert
open scoped Classical

namespace Sharp4

theorem in_piece {a : V} {p : sharp4.Walk a a} (cy : p.IsCycle) (short : p.length ≤ 16) :
    Stays h15 p :=
  keep_h15 cy (keep_half cy (fun _ _ _ => rfl) (by omega)) short

theorem inside {a : V} {p : sharp4.Walk a a} (cy : p.IsCycle) (short : p.length ≤ 8) :
    Stays seven p :=
  keep_seven cy (in_piece cy (by omega)) short

theorem no4 : ¬ HasSimpleCycleOfLen sharp4 4 := by
  rintro ⟨_,p,cy,l⟩
  have h := bound_tri cy (keep_tri cy (inside cy (by omega)) l.le)
  omega

theorem no8 : ¬ HasSimpleCycleOfLen sharp4 8 := by
  rintro ⟨_,p,cy,l⟩
  have h := bound_seven cy (inside cy l.le)
  omega

theorem no16 : ¬ HasSimpleCycleOfLen sharp4 16 := by
  rintro ⟨_,p,cy,l⟩
  have h := bound_h15 cy (in_piece cy l.le)
  omega

theorem not_tw3 : ¬ HasTreewidthLe sharp4 3 := by
  intro tw3
  rcases erdos_gyarfas_tw3 sharp4 (fun v => (cubic v).ge) tw3 with h|h|h
  · exact no4 h
  · exact no8 h
  · exact no16 h

end Sharp4

theorem sharp4_verified :
    (∀ v, sharp4.degree v = 3) ∧ sharp4.Connected ∧ HasTreewidthLe sharp4 4 ∧
    ¬ HasTreewidthLe sharp4 3 ∧ ¬ HasSimpleCycleOfLen sharp4 4 ∧
    ¬ HasSimpleCycleOfLen sharp4 8 ∧ ¬ HasSimpleCycleOfLen sharp4 16 ∧
    HasSimpleCycleOfLen sharp4 32 :=
  ⟨Sharp4.cubic, Sharp4.conn, Sharp4.tw, Sharp4.not_tw3, Sharp4.no4, Sharp4.no8,
    Sharp4.no16, Sharp4.witness⟩

