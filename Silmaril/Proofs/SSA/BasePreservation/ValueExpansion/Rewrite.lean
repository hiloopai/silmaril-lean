module

public import Silmaril.Proofs.SSA.BasePreservation.ValueExpansion.Frame

/-! An enabled empty frame and the regularization of embedded code
let us change the argument of an arbitrary typing. -/

public section

namespace SSA.BasePreservation.ValueExpansion.Proofs
open Ref SSA.Std BaseStructure Escape Conservativity.Sequential SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l : sig.LTy}
  {L : LTyR (model N) Γ l} {m : Mode} {P : Assn (model N) Γ} {ε : Fx} {A : sig.Ty}

private theorem remove (L : LTyR (model N) Γ l) (U : Assn (model N) Γ) (h : U.Entails .emp) :
    SubD L (L.star U) := by
  induction L with
  | top => exact .top
  | prod _ _ ih ik => exact .prod ih ik
  | arr =>
    refine .arr ?_ (Fx.le_refl _)
    rintro ⟨γ, x⟩ w ⟨p, q, hp, hq, j⟩
    have e : q = emp := h γ hq
    subst q
    rwa [join_func j (join_emp p)]

private theorem loose {u : Reg sig Δ l} {σ τ : Subst Δ Γ}
    (h : Agree P σ τ) (d : Proven (.reg m L ((embed (model N) u).subst σ) P ε)) :
    Proven (.reg m L ((embed (model N) u).subst τ) P Fx.none) := by
  rw [← embed_subst] at d
  have b := mono (Tightening.regular_reg d) (fun _ e => e.1)
  rw [embed_subst] at b
  let U := (CallDomain.enabled P).and .emp
  have a := frame_reg (F := U) (τ := τ) b (fun γ ⟨_, he, _⟩ => h γ he)
  refine .conseq (.narrowReg a (remove L U (fun _ _ x => x.2))) ?_
  exact fun _ w hw => ⟨w, emp, hw, ⟨⟨w, hw⟩, rfl⟩, join_emp w⟩

theorem change_arg {u : Reg sig (A :: Γ) l} {v w : Tm sig .pure Γ A}
    (h : ∀ γ, (P.sat γ).Nonempty → (model N).val v γ = (model N).val w γ)
    (d : Proven (.reg m L ((embed (model N) u).subst₁ v) P ε)) :
    Proven (.reg m L ((embed (model N) u).subst₁ w) P ε) ∧
      Proven (.eqReg L ((embed (model N) u).subst₁ v) ((embed (model N) u).subst₁ w) P) := by
  have eq : Agree P ((Subst.id Γ).cons v) ((Subst.id Γ).cons w) := by
    intro γ hp
    rw [Model.substEnv_cons, Model.substEnv_cons, h γ hp]
  have x := loose eq d
  have a := toMode_reg d (Mode.Below.part _)
  have e := Der.rewrite (embed (model N) u) h a (toMode_reg x (Mode.Below.part _))
  exact ⟨.eqEffectReg x e.symmReg a, e⟩

end SSA.BasePreservation.ValueExpansion.Proofs
