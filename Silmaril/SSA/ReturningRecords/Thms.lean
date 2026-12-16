module

public import Silmaril.SSA.ReturningRecords.Defs
import Silmaril.Proofs.SSA.ReturningRecords.Normalize

/-! New normalization and record equations for Neel Krishnaswami's *ssa-v2*.
See [the notice](../../../NOTICES/KrishnaswamiSSA/README.md). -/

public section
namespace SSA.ReturningRecords

open Ref SSA.Std RecordSaturation Silmaril.SSA.AssertionCompleteness

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l k : sig.LTy}

/-- One returning run suffices for a λ_lab equation to a loop-free heap
program after any symbolic substitution with the same input sum tags.
No typing, heap bound, or agreement on individual addresses is required. -/
theorem normalize {r : Reg sig Γ l} {γ : (model N).env Γ} {σ : Subst Γ Δ}
    {w B y q} (ok : HeapProgram r) (h : Fits σ γ)
    (run : (model N).M.Exits ((realize (model N) r).den γ) w B y q) :
    ∃ s, Straight s ∧ LEqv (r.subst σ) s :=
  Proofs.normalize ok h run

end SSA.ReturningRecords
