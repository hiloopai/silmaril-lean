module

public import Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Dialect.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.ResourceMix.Dialect

/-! # Exact correspondence with typed SSA and satisfaction on either projection -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Dialect

open _root_.SSA Institution

variable {I A B : Interface.{0, 0}} {T E F G : Type} (M : Extension.Model I T E)

/-- No receptiveness, determinism or totality assumption on the Sail handler. -/
theorem compile_iff {Γ : Ctx (sig I T E)} (γ : (interp M).ctx Γ) (s u : M.State)
    (w : List (Letter I T E)) : runs M (compile w) γ s u ↔ path M w s u :=
  Proofs.compile_iff M γ s u w

theorem valid_iff (p : Sentence I T E) : valid M p ↔ holds M p := by
  simp only [valid, compile_iff, holds]

theorem valid_left (X : Model I A B T E F G) (p : Sentence (Extension.sum I A) T (E ⊕ F)) :
    valid (joint.obj X) (p.map add) ↔ valid (realize.obj (keepLeft.obj X)) p :=
  (valid_iff ..).trans ((left.sat X p).trans (valid_iff ..).symm)

theorem valid_right (X : Model I A B T E F G) (p : Sentence (Extension.sum I B) T (E ⊕ G)) :
    valid (joint.obj X) (p.map insert) ↔ valid (realize.obj (keepRight.obj X)) p :=
  (valid_iff ..).trans ((right.sat X p).trans (valid_iff ..).symm)

end Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Dialect
