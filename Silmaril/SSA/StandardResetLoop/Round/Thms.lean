module

public import Silmaril.SSA.StandardResetLoop.Defs
import Silmaril.Proofs.SSA.StandardResetLoop.Round

/-! Defined endpoints and a derivable round equation in the original
standard heap of Neel Krishnaswami, *ssa-v2*, base §4.9. -/

public section

namespace SSA.StandardResetLoop

open StandardReset Ref Silmaril.SSA.FixIgnores

theorem precise : Silmaril.SSA.FixIgnores.Precise wide := Proofs.precise

/-- Holding the first vertex makes the extra edge unavailable. -/
theorem same_domain : inv held triangle = header := Proofs.same

theorem inhabited : (Heap.single 0 (.num 0)).union (edge 1 2) ∈ header.at sample .unit :=
  Proofs.inhabited

/-- The original round and both sides of the premise are partially typed. -/
theorem rounds : Der sg E (.lab .part exits body header) ∧
    Der sg E (.lab .part exits modified header) ∧
    Der sg E (.lab .part exits (hv wide modified) header) :=
  ⟨Proofs.raw, Proofs.after, Proofs.broad Proofs.after⟩

theorem endpoints : Der sg E (.lab .part header loop header) ∧
    Der sg E (.lab .part header (hv wide loop) header) :=
  ⟨.fix .stoup rounds.1, Proofs.broad (.fix .stoup rounds.1)⟩

/-- The printed premise, with no extra equation in the signature. -/
theorem premise : Der sg E (.eqLab exits modified (hv wide modified) header) := Proofs.premise

/-- Both the author's nominal model and the earlier one-bit test
accept the loop equation at every input and frame. -/
theorem agreement : EqLab header loop (hv wide loop) header ∧
    StandardReset.Test (.eqLab header loop (hv wide loop) header) :=
  ⟨ResetReflection.of_der Std.equivariant Std.noInvent Heap.w1 Std.w2 precise
    Std.specs_valid (fun _ _ _ _ h => h.elim) premise endpoints.1,
    StandardReset.cannot_separate precise premise⟩

end SSA.StandardResetLoop
