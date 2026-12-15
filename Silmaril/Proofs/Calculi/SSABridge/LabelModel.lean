module

public import Silmaril.Calculi.SSABridge.Labels.Thms
public import Silmaril.Calculi.SSABridge.Relational.Thms
public import Silmaril.SSA.Krishnaswami.Trans.Denot.Thms

/-! Recover each finite relation from the numbered exits of its compiled region. -/

public section

namespace Silmaril.Calculi.SSABridge.Relational.Proofs

open Isotope Isotope.Morphism.SSAIter

universe u

variable {S : SSA.Sig} (I : SSA.Interp S SSA.TypeModel.rel.{u})
  {Γ K : SSA.Ctx S}

/-- Each typed tag names a label with a payload of that label's type. -/
theorem tag_decomposition (y : I.ty (SSA.lty K).erase) :
    ∃ (A : S.Ty) (i : SSA.Var K A) (v : I.ty A),
      pack I (SSA.lty K).erase y = recordTag (index i).val (pack I A v) := by
  induction K with
  | nil => exact y.elim
  | cons A K ih =>
    cases y with
    | inl old =>
      obtain ⟨B, i, v, h⟩ := ih old
      exact ⟨B, .s i, v, congrArg Value.inl h⟩
    | inr v => exact ⟨A, .z, v, rfl⟩

theorem record_iff (r : SSA.Reg S Γ (SSA.lty K)) (d : I.ctx Γ) (l : Nat) (v : Value (Atom I)) :
    LambdaSSA.Semantics.Region.Eval (step I) (envOfBound (environment I Γ d))
      (recordRegion r) () l v () ↔
    l < K.length ∧ ∃ y, y ∈ I.interpL r d ∧ pack I (SSA.lty K).erase y = recordTag l v := by
  rw [recordRegion_eval_iff r (envOfBound_agrees (environment I Γ d)), labelCode, eval_iff, I.interp_D_reg]

theorem record_interp_eq_iff (r t : SSA.Reg S Γ (SSA.lty K)) :
    I.interpL r = I.interpL t ↔ ∀ d l v,
      LambdaSSA.Semantics.Region.Eval (step I) (envOfBound (environment I Γ d))
        (recordRegion r) () l v () ↔
      LambdaSSA.Semantics.Region.Eval (step I) (envOfBound (environment I Γ d))
        (recordRegion t) () l v () := by
  constructor
  · intro h d l v
    rw [record_iff, record_iff, h]
  · intro h
    funext d
    apply Set.ext
    intro y
    obtain ⟨A, i, v, hv⟩ := tag_decomposition I y
    have returns (w : SSA.Reg S Γ (SSA.lty K)) :
        LambdaSSA.Semantics.Region.Eval (step I) (envOfBound (environment I Γ d))
          (recordRegion w) () (index i).val (pack I A v) () ↔ y ∈ I.interpL w d := by
      rw [record_iff, ← hv]
      constructor
      · rintro ⟨_, z, hz, he⟩
        exact pack_injective I _ he ▸ hz
      · exact fun hy => ⟨(index i).isLt, y, hy, rfl⟩
    exact (returns r).symm.trans ((h _ _ _).trans (returns t))

end Silmaril.Calculi.SSABridge.Relational.Proofs
