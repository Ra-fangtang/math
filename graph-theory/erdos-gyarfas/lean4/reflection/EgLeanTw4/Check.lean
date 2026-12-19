import EgLeanTw4.Cert

namespace EgLean.Tw4

set_option trustEvalAsAxioms true in
/-- Compiled certificate evaluation on all 2,460 treewidth-4 pieces (234,360 labeled placements).
Every cycle rejection, terminal-path conflict, and piece isomorphism is explicitly witness-validated
by the Layer-1 validators whose soundness is proved in the pure Lean 4 kernel in `EgLean.Treewidth4Sound`. -/
theorem tw4_closure_certified : checkTw4Closure types4Pieces = true := by
  native_decide

end EgLean.Tw4
