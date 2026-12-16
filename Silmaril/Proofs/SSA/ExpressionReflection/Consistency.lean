module

public import Silmaril.SSA.ExpressionReflection.Focus.Thms
public import Silmaril.SSA.ExpressionReflection.Model.Thms

public section

namespace SSA.ExpressionReflection.Proofs

open LexEquations

variable {S : Sig} {Γ : Ctx S}

private theorem context (M : Model S) (h : ∀ ⦃A : S.Ty⦄ (_ : Var Γ A), Nonempty (A.interp M.base)) :
    Nonempty (M.interp.ctx Γ) := by
  induction Γ with
  | nil => exact ⟨()⟩
  | cons A Γ ih =>
    obtain ⟨x⟩ := h .z
    obtain ⟨γ⟩ := ih fun _ y => h (.s y)
    exact ⟨(γ, x)⟩

/-- For arbitrary pure instructions, absence of a pure contradiction
is exactly realizability of the context in an action-tree model. -/
theorem possible_iff_model (Γ : Ctx S) :
    Possible Γ ↔ ∃ M : Model S, Nonempty (M.interp.ctx Γ) := by
  constructor
  · intro h
    obtain ⟨H, k⟩ := exists_support h
    let X := Names Γ
    let M : Model S := ⟨H.base X, fun p a =>
      Classical.choice ((support_nonempty H X _).2
        (H.pop p ((support_nonempty H X _).1 ⟨a⟩)))⟩
    exact ⟨M, context M (fun _ x => (support_nonempty H X _).2 (k x))⟩
  · rintro ⟨M, ⟨γ⟩⟩ ⟨v⟩
    exact PEmpty.elim (M.interp.interpP v γ)

/-- Exact consistency criterion for λ_iter at any input context. -/
theorem possible_iff_separate (Γ : Ctx S) :
    Possible Γ ↔ ¬ Eqv (.inl .unit : Tm S .imp Γ (.sum .unit .unit)) (.inr .unit) := by
  constructor
  · intro k h
    obtain ⟨M, ⟨γ⟩⟩ := (possible_iff_model Γ).mp k
    let a : Tm S .pure Γ (.sum .unit .unit) := .inl .unit
    let b : Tm S .pure Γ (.sum .unit .unit) := .inr .unit
    have h' : Eqv a.up b.up := by simpa only [a, b, Tm.up] using h
    have e := M.interp.sound h'
    rw [M.interp.interp_up, M.interp.interp_up] at e
    have e' := congrFun e γ
    change Tree.ret (R := M.Reply) (M.interp.interpP a γ) = Tree.ret (M.interp.interpP b γ) at e'
    have impossible := Tree.ret_inj e'
    simp only [a, b, Interp.interpP] at impossible
    change (Sum.inl () : PUnit ⊕ PUnit) = Sum.inr () at impossible
    cases impossible
  · rintro h ⟨v⟩
    apply h
    apply ExprEq.sound (F := .value)
    exact ExprEq.initial_of_pure v trivial trivial

end SSA.ExpressionReflection.Proofs
