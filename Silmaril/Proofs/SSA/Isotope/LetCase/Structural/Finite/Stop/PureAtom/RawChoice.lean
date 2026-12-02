module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Defs

/-! # Proofs for choice models as raw interaction-tree primitives -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice

open LambdaSSA.Semantics.Interaction (Event Primitive request)
open Silmaril.Isotope.Semantics (encodeValue encodeValue_injective)
open Silmaril.Elgot.ITree (Tree vis)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {ch : Choice α Φ} {f : Φ}

set_option backward.isDefEq.respectTransparency false

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- Product-generated results always have their code-model value. -/
theorem pureValue_isSome : (T : Ty α) → ProdTy T → (leaf : (a : α) → LeafPath T a → Code Φ) →
    ∃ v, pureValue T leaf = some v
  | .base a, _, leaf => ⟨_, rfl⟩
  | .unit, _, _ => ⟨_, rfl⟩
  | .product A B, h, leaf => by
    obtain ⟨x, hx⟩ := pureValue_isSome A h.1 (fun a p => leaf a (.fst p))
    obtain ⟨y, hy⟩ := pureValue_isSome B h.2 (fun a p => leaf a (.snd p))
    exact ⟨(x, y), by simp only [pureValue, hx, hy, Option.bind_some, Option.map_some]⟩
  | .coprod _ _, h, _ => h.elim
  | .empty, h, _ => h.elim

theorem pureAnswer_isSome_proof (htot : ChoiceTotal pe ch) (hf : IsPure pe f)
    (a : CVal α Φ (instrSrc (τ := Ty α) f)) : ∃ V, pureAnswer ch f a = some V := by
  classical
  unfold pureAnswer
  by_cases hp : ProdTy (instrTrg (τ := Ty α) f)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hp)]
    exact pureValue_isSome _ hp _
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hp)]
    exact htot f hf hp _

theorem eval_of_pureAnswer_proof (hf : IsPure pe f) (a : CVal α Φ (instrSrc (τ := Ty α) f))
    {V : CVal α Φ (instrTrg (τ := Ty α) f)} (hV : pureAnswer ch f a = some V) :
    (choiceModel pe ch).eval f a = pure V := by
  classical
  unfold pureAnswer at hV
  simp only [choiceModel, hf, ite_true, hV]

theorem prim_of_pureAnswer_proof (hf : IsPure pe f) (a : CVal α Φ (instrSrc (τ := Ty α) f))
    {V : CVal α Φ (instrTrg (τ := Ty α) f)} (hV : pureAnswer ch f a = some V) :
    choicePrimitive pe ch f (encodeValue _ _ a) = pure (encodeValue _ _ V) := by
  classical
  have h : ∃ b : CVal α Φ (instrSrc (τ := Ty α) f),
      encodeValue _ (instrSrc (τ := Ty α) f) b = encodeValue _ _ a := ⟨a, rfl⟩
  have hc : h.choose = a := encodeValue_injective _ _ h.choose_spec
  unfold choicePrimitive
  rw [ite_eq_left_of_eq_true _ _ (eq_true hf), dite_eq_left_of_eq_true (eq_true h)]
  simp only [hc, hV]

/-- **Declared-pure calls.** Under a total choice, a declared-pure call on an
encoded typed argument returns the encoding of the choice model's answer,
with no event. -/
theorem prim_pure_proof (htot : ChoiceTotal pe ch) (hf : IsPure pe f) (a : CVal α Φ (instrSrc (τ := Ty α) f)) :
    ∃ V, (choiceModel pe ch).eval f a = pure V ∧
      choicePrimitive pe ch f (encodeValue _ _ a) = pure (encodeValue _ _ V) := by
  obtain ⟨V, hV⟩ := pureAnswer_isSome_proof htot hf a
  exact ⟨V, eval_of_pureAnswer_proof hf a hV, prim_of_pureAnswer_proof hf a hV⟩

/-- Any call of an instruction that is not declared pure, on any raw
argument, is the free request. -/
theorem prim_request_proof (hf : ¬ IsPure pe f) (x : _root_.Silmaril.Isotope.Value (RAtom α Φ)) :
    choicePrimitive pe ch f x = request f x := by
  classical
  unfold choicePrimitive
  rw [ite_eq_right_of_eq_false _ _ (eq_false hf)]

/-- **Other calls.** One event with the instruction and its argument, then
the reply. The choice model leaves the same call pending. -/
theorem prim_effectful_proof (hf : ¬ IsPure pe f) (a : CVal α Φ (instrSrc (τ := Ty α) f)) :
    (choiceModel pe ch).eval f a = pending f a ∧
      choicePrimitive pe ch f (encodeValue _ _ a) = Silmaril.Elgot.ITree.vis (Event.call f (encodeValue _ _ a)) pure := by
  classical
  refine ⟨by simp only [choiceModel, hf, ite_false], ?_⟩
  unfold choicePrimitive
  rw [ite_eq_right_of_eq_false _ _ (eq_false hf)]
  rfl

/-- Two visible steps with different events differ at the first observation. -/
theorem vis_ne_of_event_ne_proof {A : Type} {B : Type} {e₁ e₂ : Event Φ A (_root_.Silmaril.Isotope.Value A)}
    (k₁ k₂ : _root_.Silmaril.Isotope.Value A → Tree (Event Φ A) B) (h : e₁ ≠ e₂) :
    Silmaril.Elgot.ITree.vis e₁ k₁ ≠ Silmaril.Elgot.ITree.vis e₂ k₂ := by
  intro hv
  have h1 := congrArg (fun t : Tree (Event Φ A) B => t.observe 1) hv
  change Part.some _ = Part.some _ at h1
  have h2 := Part.some_injective h1
  cases h2
  exact h rfl

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice
