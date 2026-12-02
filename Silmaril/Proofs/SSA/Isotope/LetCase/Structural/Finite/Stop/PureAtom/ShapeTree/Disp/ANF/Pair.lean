module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Pair.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Lift
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Effect

/-! # Proofs for requests inside pair components -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PairExample.PairProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open EffectExample (EOp oneAtom)
open EffectExample.ExampleProofs (pureSum k1_eff k2_eff env1 env1_separated xF)

theorem pair12_typed : HasType EOp Γ₀ oneAtom pair12 PP := .pair (.op .bv) (.op .bv)
theorem seq_body_typed : HasType EOp Γ₀ (oneAtom.snoc (.base ()))
    (.let₁ (.op .k2 (.bv 1)) (.pair (.bv 1) (.bv 0))) PP := .let₁ (.op .bv) (.pair .bv .bv)
theorem swap_body_typed : HasType EOp Γ₀ (oneAtom.snoc (.base ()))
    (.let₁ (.op .k1 (.bv 1)) (.pair (.bv 0) (.bv 1))) PP := .let₁ (.op .bv) (.pair .bv .bv)
theorem pair21_typed : HasType EOp Γ₀ oneAtom pair21 PP := .let₁ (.op .bv) swap_body_typed

/-- **Pair components are sequenced left to right, natively.** -/
theorem pair12_seq : Equiv (false : Bool) Γ₀ oneAtom pair12 seq12 PP :=
  ANFProofs.pair_seq (.op .bv) (.op .bv)

/-- **Completeness** for requests inside a pair, from ordinary typings. -/
theorem complete (d₁ : Derivation EOp Γ₀ oneAtom pair12 PP) (d₂ : Derivation EOp Γ₀ oneAtom pair21 PP) :
    AbortEquiv (false : Bool) Γ₀ oneAtom pair12 pair21 PP ↔ ValidAt false d₁ d₂ :=
  ANFProofs.typed_iff (ShapeTreeProofs.pureInhabited_of_pureSum pureSum) d₁ d₂

/-- **The component order is observable**: `(k1(x), k2(x))` first requests
`k1`, the swapped sequencing first requests `k2`. -/
theorem order_separates (d₁ : Derivation EOp Γ₀ oneAtom pair12 PP)
    (d₂ : Derivation EOp Γ₀ oneAtom pair21 PP) : ¬ ValidAt false d₁ d₂ := by
  intro h
  have htot : ChoiceTotal false (SumPayloadProofs.leftChoice (α := Unit) (Φ := EOp)) :=
    fun g hg _ => SumPayloadProofs.leftChoice_total pureSum g hg
  let ch := SumPayloadProofs.leftChoice (α := Unit) (Φ := EOp)
  have run := SumPayloadProofs.mrun_of_validAt (SumPayloadProofs.choice_pure htot) h env1
  let k₁ := Classical.choice (Derivation.ofHasType seq_body_typed)
  let k₂ := Classical.choice (Derivation.ofHasType swap_body_typed)
  let D₁ : Derivation EOp Γ₀ oneAtom seq12 PP := .let₁ (.op (f := EOp.k1) xF.derivation) k₁
  let D₂ : Derivation EOp Γ₀ oneAtom pair21 PP := .let₁ (.op (f := EOp.k2) xF.derivation) k₂
  have r₁ := ReplyQueryProofs.choiceRuns_of_abortEquiv D₁ d₁ (.equiv pair12_seq.symm) ch htot env1
    env1_separated
  have r₂ := ReplyQueryProofs.choiceRuns_of_abortEquiv d₂ D₂ (.equiv (.refl pair21_typed)) ch htot env1
    env1_separated
  have e₁ := FreeReqProofs.mrun_req (ch := ch) k1_eff xF.derivation k₁ env1 (FreeReqProofs.mrun_free ch xF env1)
  have e₂ := FreeReqProofs.mrun_req (ch := ch) k2_eff xF.derivation k₂ env1 (FreeReqProofs.mrun_free ch xF env1)
  obtain ⟨hg, -⟩ := ClosureProofs.heads (e₁.symm.trans (r₁.trans (run.trans (r₂.trans e₂))))
  cases hg

theorem order_separates_native : ¬ AbortEquiv (false : Bool) Γ₀ oneAtom pair12 pair21 PP := by
  intro hab
  obtain ⟨d₁⟩ := Derivation.ofHasType pair12_typed
  obtain ⟨d₂⟩ := Derivation.ofHasType pair21_typed
  exact order_separates d₁ d₂ (validAt_of_abortEquiv _ _ hab)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PairExample.PairProofs
