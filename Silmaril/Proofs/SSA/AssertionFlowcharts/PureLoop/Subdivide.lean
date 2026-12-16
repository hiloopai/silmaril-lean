module

public import Silmaril.SSA.AssertionFlowcharts.PureLoop.Defs

public section

namespace Silmaril.SSA.AssertionFlowcharts.PureLoop.Proofs

open _root_.SSA Ref Nom AssertionCompleteness

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {A B : S.Ty}

variable {v : Transition Γ A B} {γ : I.env Γ} {y : I.ty B} {a b : I.ty A}

private theorem left : I.val (subdivide v) (γ, .inl a) = .inr (.inr a) := by
  simp only [subdivide, Model.val, Model.var]

private theorem right : I.val (subdivide v) (γ, .inr a) =
    Sum.map id Sum.inl (I.val v (γ, a)) := by
  simp only [subdivide, Model.val, Model.var, I.val_ren, I.renEnv_lift, I.renEnv_wk]
  cases I.val v (γ, a) <;> rfl

private theorem expand (h : Ends I v γ y a) : Ends I (subdivide v) γ y (.inl a) := by
  induction h with
  | exit he => exact .step left (.exit (by rw [right, he]; rfl))
  | step he _ ih => exact .step left (.step (by rw [right, he]; rfl) ih)

private theorem project {s : I.ty (.sum A A)} (h : Ends I (subdivide v) γ y s) :
    Ends I v γ y (s.elim id id) := by
  induction h with
  | @exit s he =>
    cases s with
    | inl a => rw [left] at he; cases he
    | inr a =>
      rw [right] at he
      cases h : I.val v (γ, a) <;> rw [h] at he
      · exact .exit (h.trans (congrArg _ (Sum.inl.inj he)))
      · cases he
  | @step s s' he _ ih =>
    cases s with
    | inl a =>
      rw [left] at he
      obtain rfl := Sum.inr.inj he
      exact ih
    | inr a =>
      rw [right] at he
      cases h : I.val v (γ, a) <;> rw [h] at he
      · cases he
      · obtain rfl := Sum.inr.inj he
        exact .step h ih

theorem subdivide_iff : Ends I (subdivide v) γ y (.inl a) ↔ Ends I v γ y a :=
  ⟨fun h => project h, expand⟩

end Silmaril.SSA.AssertionFlowcharts.PureLoop.Proofs
