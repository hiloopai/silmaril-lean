module

public import Silmaril.Proofs.SSA.BasePreservation.BindBeta.Single
public import Silmaril.Proofs.SSA.BasePreservation.BindBeta.Sections
import Silmaril.SSA.RuleCorrespondence.Control

/-! Change the actual argument on an already checked graph. -/

public section

namespace SSA.BasePreservation.BindBeta.Proofs
open Ref SSA.Std BaseStructure Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy} {A : sig.Ty}
  {P : Assn (model N) Γ} {L : LTyR (model N) Γ l} {r : RTm (model N) Γ l .reg}
  {μ : Mode} {ε : Fx} {σ : Subst Γ (A :: Γ)} {v w : Tm sig .pure Γ A}

private theorem part (h : Proven (.reg μ L r P ε)) : Proven (.reg .part L r P ε) := by
  cases μ
  · exact h
  · exact .forgetReg h

theorem change_arg (h : σ.comp ((Subst.id Γ).cons v) = Subst.id Γ)
    (eq : ∀ γ, (P.sat γ).Nonempty → (model N).val v γ = (model N).val w γ)
    (d : Proven (.reg μ L r P ε)) :
    Proven (.reg μ L ((r.subst σ).subst₁ w) P ε) ∧ Proven (.eqReg L r ((r.subst σ).subst₁ w) P) := by
  have a := RootBeta.apply_lam (.lam (one d h)) w
  have t : Proven (.reg μ L ((r.subst σ).subst₁ w) P ε) :=
    .conseq a (fun γ p hp => ⟨hp, (eq γ ⟨p, hp⟩).symm⟩)
  have e : (r.subst σ).subst₁ v = r := by
    rw [RTm.subst₁, subst_subst, h, RuleCorrespondence.subst_identity]
  have dt : Proven (.reg .part L ((r.subst σ).subst₁ v) P ε) := by rw [e]; exact part d
  refine ⟨t, ?_⟩
  have q := Der.rewrite (r.subst σ) eq dt (part t)
  rwa [e] at q

end SSA.BasePreservation.BindBeta.Proofs
