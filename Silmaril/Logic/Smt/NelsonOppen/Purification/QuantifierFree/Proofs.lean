module

public import Silmaril.Logic.Smt.NelsonOppen.Purification.Defs
public import Silmaril.Logic.Smt.NelsonOppen.StableInfinite.Defs

public section

namespace Silmaril.Logic.Smt.NelsonOppen.Purification.QuantifierFreeProofs

open StableInfinite

variable {S : Type} {L R : Language S} {k m : Nat} {Γ : Fin k → S} {Δ : Fin m → S}

private theorem assertion_quantifierFree (a : Assertion L Γ) (e : ScopeExtension Γ Δ) :
    QuantifierFree (a.toFormula e) := by
  cases a with
  | eq positive lhs rhs => cases positive <;> exact True.intro
  | rel positive r args => cases positive <;> exact True.intro

theorem finish_quantifierFree {α : Family S} (p : Program L R α Γ) :
    (∀ φ ∈ p.finish.output.left, QuantifierFree φ) ∧
      (∀ ψ ∈ p.finish.output.right, QuantifierFree ψ) := by
  induction p with
  | done _ => constructor <;> intro _ h <;> exact nomatch h
  | define op _ _ ih =>
    cases op with
    | inl _ => exact ⟨List.forall_mem_cons.mpr ⟨True.intro, ih.1⟩, ih.2⟩
    | inr _ => exact ⟨ih.1, List.forall_mem_cons.mpr ⟨True.intro, ih.2⟩⟩
  | assertLeft a _ ih =>
    exact ⟨List.forall_mem_cons.mpr ⟨assertion_quantifierFree a _, ih.1⟩, ih.2⟩
  | assertRight a _ ih =>
    exact ⟨ih.1, List.forall_mem_cons.mpr ⟨assertion_quantifierFree a _, ih.2⟩⟩

end Silmaril.Logic.Smt.NelsonOppen.Purification.QuantifierFreeProofs
