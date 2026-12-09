module

public import Silmaril.Proofs.Semantics.SparcTso.Phased.Termination
public import Silmaril.Semantics.SparcTso.Execution.Thms

/-!
# SPARC TSO phased executions: the TSO instance
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Phased

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.SparcTso.Phased
open Silmaril.Semantics.Pomset

universe u v w

variable {Loc : Type v} {Val : Type w} [DecidableEq Loc]

theorem fp_nonempty {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} {s : Footstep Loc Val}
    (h : FP P Λ s) : Nonempty P.E := by
  induction h with
  | act P e => exact ⟨e⟩
  | seq P D _ _ _ _ _ _ _ _ ih₁ _ => obtain ⟨x⟩ := ih₁; exact ⟨x.1⟩
  | par P D _ _ _ _ _ _ _ _ _ _ _ _ ih₁ _ => obtain ⟨x⟩ := ih₁; exact ⟨x.1⟩

/-- Only non-empty pomsets have TSO executions. -/
theorem exec_nonempty {P : Pomset.{u} (Act Loc Val)} {r : BState Loc Val × BState Loc Val}
    (h : r ∈ Exec P) : Nonempty P.E := by
  obtain ⟨-, Λ, -, s, ⟨hfp, -, -⟩, -, -⟩ := h
  exact fp_nonempty hfp

theorem tso_validPhase_nonempty (t : Triple Loc Val (BState Loc Val))
    (h : ValidPhase Exec t) : Nonempty t.2.1.E :=
  exec_nonempty h.2

end Silmaril.Proofs.Semantics.SparcTso.Phased
