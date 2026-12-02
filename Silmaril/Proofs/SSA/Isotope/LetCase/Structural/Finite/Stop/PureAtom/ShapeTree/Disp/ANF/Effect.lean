module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Effect.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF

/-! # Proofs for requests in argument positions -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.EffectExample.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

theorem k1_eff : ¬ IsPure (false : Bool) EOp.k1 := fun h => by cases h
theorem k2_eff : ¬ IsPure (false : Bool) EOp.k2 := fun h => by cases h

theorem pureSum : PureSum (α := Unit) (Φ := EOp) false := by
  intro f hf
  cases f with
  | s => exact ⟨trivial, trivial⟩
  | k1 => exact absurd hf k1_eff
  | k2 => exact absurd hf k2_eff

theorem pureShaped : PureShaped (α := Unit) (Φ := EOp) false := by
  intro f hf
  cases f with
  | s => exact .inr ⟨_, _, rfl⟩
  | k1 => exact absurd hf k1_eff
  | k2 => exact absurd hf k2_eff

theorem atomic : Atomic oneAtom := fun i => ⟨(), by fin_cases i; rfl⟩

theorem nest12_typed : HasType EOp Γ₀ oneAtom nest12 (.base ()) := .op (.op .bv)
theorem nest21_typed : HasType EOp Γ₀ oneAtom nest21 (.base ()) := .op (.op .bv)
theorem caseEff_typed : HasType EOp Γ₀ oneAtom caseEff (.base ()) :=
  .case (.op (.op .bv)) (.op .bv) .bv

/-- **The nested form is natively the explicit left-to-right bind**, by
`letEta` and the argument law `bindOp`. -/
theorem nest12_bind : Equiv (false : Bool) Γ₀ oneAtom nest12 bind12 (.base ()) :=
  (Equiv.letEta nest12_typed).symm.trans
    ((Equiv.bindOp (.op .bv) (.bv : HasType EOp Γ₀ (oneAtom.snoc (.base ())) (.bv 0) _)).trans
      (Equiv.let₁ (.refl (.op .bv)) (Equiv.letEta (.op .bv))))

theorem nest21_bind : Equiv (false : Bool) Γ₀ oneAtom nest21 bind21 (.base ()) :=
  (Equiv.letEta nest21_typed).symm.trans
    ((Equiv.bindOp (.op .bv) (.bv : HasType EOp Γ₀ (oneAtom.snoc (.base ())) (.bv 0) _)).trans
      (Equiv.let₁ (.refl (.op .bv)) (Equiv.letEta (.op .bv))))

/-- **Completeness** for the two orders, from ordinary typings. -/
theorem complete (d₁ : Derivation EOp Γ₀ oneAtom nest12 (.base ())) (d₂ : Derivation EOp Γ₀ oneAtom nest21 (.base ())) :
    AbortEquiv (false : Bool) Γ₀ oneAtom nest12 nest21 (.base ()) ↔ ValidAt false d₁ d₂ :=
  ANFProofs.eff_iff pureSum pureShaped atomic d₁ d₂ trivial trivial

/-- Completeness with an effectful `case` scrutinee. -/
theorem complete_case (d₁ : Derivation EOp Γ₀ oneAtom nest12 (.base ()))
    (d₂ : Derivation EOp Γ₀ oneAtom caseEff (.base ())) :
    AbortEquiv (false : Bool) Γ₀ oneAtom nest12 caseEff (.base ()) ↔ ValidAt false d₁ d₂ :=
  ANFProofs.eff_iff pureSum pureShaped atomic d₁ d₂ trivial ⟨trivial, trivial, trivial⟩

section Sep

abbrev in0 : CVal Unit EOp (.base ()) := (Code.input 0 : Code EOp)
@[expose] noncomputable def env1 : BoundEnv (CVal Unit EOp) oneAtom := BoundEnv.snoc (fun i => i.elim0) in0
theorem env1_separated : Separated env1 := fun i j _ _ _ _ _ => Subsingleton.elim i j

abbrev xF : Free EOp (false : Bool) oneAtom (.base ()) := .var 0 () rfl
abbrev yF : Free EOp (false : Bool) (oneAtom.snoc (.base ())) (.base ()) := .var 0 () rfl

/-- **Oppositely ordered requests separate.** -/
theorem order_separates (d₁ : Derivation EOp Γ₀ oneAtom nest12 (.base ()))
    (d₂ : Derivation EOp Γ₀ oneAtom nest21 (.base ())) : ¬ ValidAt false d₁ d₂ := by
  intro h
  have htot : ChoiceTotal false (SumPayloadProofs.leftChoice (α := Unit) (Φ := EOp)) :=
    fun g hg _ => SumPayloadProofs.leftChoice_total pureSum g hg
  let ch := SumPayloadProofs.leftChoice (α := Unit) (Φ := EOp)
  have run := SumPayloadProofs.mrun_of_validAt (SumPayloadProofs.choice_pure htot) h env1
  let D₁ : Derivation EOp Γ₀ oneAtom bind12 (.base ()) := .let₁ (.op (f := EOp.k2) xF.derivation) (.op (f := EOp.k1) yF.derivation)
  let D₂ : Derivation EOp Γ₀ oneAtom bind21 (.base ()) := .let₁ (.op (f := EOp.k1) xF.derivation) (.op (f := EOp.k2) yF.derivation)
  have r₁ := ReplyQueryProofs.choiceRuns_of_abortEquiv D₁ d₁ (.equiv nest12_bind.symm) ch htot env1 env1_separated
  have r₂ := ReplyQueryProofs.choiceRuns_of_abortEquiv d₂ D₂ (.equiv nest21_bind) ch htot env1 env1_separated
  have e₁ := FreeReqProofs.mrun_req (ch := ch) k2_eff xF.derivation (.op (f := EOp.k1) yF.derivation) env1
    (FreeReqProofs.mrun_free ch xF env1)
  have e₂ := FreeReqProofs.mrun_req (ch := ch) k1_eff xF.derivation (.op (f := EOp.k2) yF.derivation) env1
    (FreeReqProofs.mrun_free ch xF env1)
  obtain ⟨hg, -⟩ := ClosureProofs.heads (e₁.symm.trans (r₁.trans (run.trans (r₂.trans e₂))))
  cases hg

theorem order_separates_native : ¬ AbortEquiv (false : Bool) Γ₀ oneAtom nest12 nest21 (.base ()) := by
  intro hab
  obtain ⟨d₁⟩ := Derivation.ofHasType nest12_typed
  obtain ⟨d₂⟩ := Derivation.ofHasType nest21_typed
  exact order_separates d₁ d₂ (validAt_of_abortEquiv _ _ hab)

end Sep

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.EffectExample.ExampleProofs
