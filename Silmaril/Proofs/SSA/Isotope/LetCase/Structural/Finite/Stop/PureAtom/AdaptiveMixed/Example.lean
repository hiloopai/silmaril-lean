module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveMixed.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveAlias.Example.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveMixed

/-! # Proofs for a repeated lookup after a lookup on the payload -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveMixed.Example.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open Stop.Pure (ValidAt)
open SumPayloadProofs (pinChoice leftChoice)
open AdaptiveAlias.Example

theorem find_pure : IsPure (false : Bool) FindOp.find := rfl

theorem pureSum : PureSum (α := Unit) (Φ := FindOp) false := by
  intro f hf
  cases f with
  | find => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | send => cases hf

/-- Keep `find(a)`, drop the repeat. -/
def keep : Fin 2 → Option (Fin 1) := Fin.cases (some 0) (fun _ => none)

/-- The kept list: `find(a)` alone. -/
theorem findPayload_spec : ∀ i j, keep i = some j →
    findPayload j = findBoth i ∧ findBoth i ≠ branchKey FindOp.find input (.base ()) := by
  intro i j h
  cases i using Fin.cases with
  | zero =>
    cases h
    refine ⟨rfl, fun e => ?_⟩
    have terms := congrArg (fun q : Query FindOp (oneAtom.snoc (.base ())) =>
      (q.arg.term : Tm Empty FindOp 2)) e
    exact absurd (Tm.bv.inj terms) (by decide)
  | succ i => cases h

theorem repeat_spec : ∀ i, keep i = none →
    findBoth i = branchKey FindOp.find input (.base ()) := by
  intro i h
  cases i using Fin.cases with
  | zero => cases h
  | succ i => rfl

/-- The exact repeat after `find(a)` is natively the left injection of the
first payload. -/
theorem repeat_equiv :
    AbortEquiv false Γ₀ oneAtom
      (.case (.op .find (input.term (Φ := FindOp))) (bindQueries findBoth returnBoth) rightPair)
      (.case (.op .find (input.term (Φ := FindOp))) (bindQueries findPayload returnWithPayload)
        rightPair) pairTy :=
  .equiv (AdaptiveMixedProofs.normalize_left find_pure find_trg input findBoth
    (fun i => by cases i using Fin.cases <;> exact find_pure) findPayload (fun _ => find_pure)
    keep findPayload_spec repeat_spec
    returnBothDerivation.toHasType rightPairDerivation.toHasType)

/-- A repeat in the right branch is natively the right injection. -/
theorem repeat_right_equiv :
    AbortEquiv false Γ₀ oneAtom
      (.case (.op .find (input.term (Φ := FindOp))) (.inl (.bv 0)) (bindQueries findRight (.bv 0)))
      (.case (.op .find (input.term (Φ := FindOp))) (.inl (.bv 0))
        (bindQueries noRight (.inr (.bv 0)))) ansTy :=
  .equiv (AdaptiveMixedProofs.normalize_right find_pure find_trg input findRight
    (fun _ => find_pure) noRight (fun j => j.elim0) (fun _ => none) (fun _ j _ => j.elim0)
    (fun _ _ => rfl) (varDerivation (Δ := (oneAtom.snoc .unit).snoc ansTy) 0 rfl).toHasType
    (Derivation.inl (B := Ty.unit) (varDerivation (Φ := FindOp) (Δ := oneAtom.snoc (.base ())) 0 rfl) :
      Derivation FindOp Γ₀ _ _ ansTy).toHasType)

/-- `find(input 0)` finds `input 5` and `find(input 5)` finds `input 6`. -/
noncomputable def ch : Choice Unit FindOp :=
  pinChoice (pinChoice leftChoice FindOp.find (Code.input 5) (Sum.inl (Code.input 6 : Code FindOp)))
    FindOp.find (Code.input 0) (Sum.inl (Code.input 5 : Code FindOp))

theorem ch_total : ChoiceTotal false ch :=
  AdaptiveSumProofs.pin_total (AdaptiveSumProofs.pin_total
    (fun g hg _ => SumPayloadProofs.leftChoice_total pureSum g hg) _ _ _) _ _ _

abbrev five : CVal Unit FindOp (.base ()) := (Code.input 5 : Code FindOp)

noncomputable def env : BoundEnv (CVal Unit FindOp) oneAtom :=
  BoundEnv.snoc (fun i => i.elim0) (Code.input 0 : CVal Unit FindOp (.base ()))

def answers (i : Fin 2) : CVal Unit FindOp (instrTrg (τ := Ty Unit) (findBoth i).op) :=
  Fin.cases (motive := fun i => CVal Unit FindOp (instrTrg (τ := Ty Unit) (findBoth i).op))
    (Sum.inl (Code.input 6 : Code FindOp)) (fun _ => Sum.inl (Code.input 5 : Code FindOp)) i

theorem answers_run (i : Fin 2) : (choiceModel false ch).eval (findBoth i).op
    ((Free.ofSymbol (Φ := FindOp) (pe := false) (findBoth i).arg).eval (env.snoc five)) =
      pure (answers i) := by
  cases i using Fin.cases with
  | zero =>
    exact SumPayloadProofs.eval_choice_sum find_pure id _
      ((SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.2)).trans
        (SumPayloadProofs.pinChoice_self _ _ _ _))
  | succ i =>
    exact SumPayloadProofs.eval_choice_sum find_pure id _ (SumPayloadProofs.pinChoice_self _ _ _ _)

theorem first_run : (choiceModel false ch).eval FindOp.find
    ((Free.ofSymbol (Φ := FindOp) (pe := false) input).eval env) =
      pure (cast (congrArg (CVal Unit FindOp) find_trg.symm) (Sum.inl (Code.input 5 : Code FindOp))) :=
  SumPayloadProofs.eval_choice_sum find_pure id _ (SumPayloadProofs.pinChoice_self _ _ _ _)

private theorem both_run {b : Tm Empty FindOp 4} (d : Derivation FindOp Γ₀ bothCtx b pairTy) :
    mrun (choiceModel false ch) (.case (opDerivation find_trg input.derivation)
        (bindDerivation findBoth d) rightPairDerivation) env =
      mrun (choiceModel false ch) d (answerEnv (env.snoc five) findBoth answers) :=
  (SumPayloadProofs.mrun_query_inl find_trg input _ _ env first_run).trans
    (MultiQueryProofs.mrun_bind _ findBoth answers answers_run d)

private theorem pure_inj {X : Type} {x y : X} (h : (pure x : CObs Unit FindOp X) = pure y) :
    x = y := by
  have mine := (MixedProofs.mem_pure (α := Unit) (Φ := FindOp) (x := x) (r := .ok x) (w := 1)).mpr
    ⟨rfl, rfl⟩
  rw [h] at mine
  exact Except.ok.inj (MixedProofs.mem_pure.mp mine).1

/-- The repeat answers like the prefix, so returning it is separated from
returning `find(a)`'s answer twice. -/
theorem both_ne_twice :
    ¬ ValidAt false (.case (opDerivation find_trg input.derivation)
        (bindDerivation findBoth returnBothDerivation) rightPairDerivation)
      (.case (opDerivation find_trg input.derivation)
        (bindDerivation findBoth returnFirstTwiceDerivation) rightPairDerivation) := by
  intro h
  have run := SumPayloadProofs.mrun_of_validAt (M := choiceModel false ch)
    (SumPayloadProofs.choice_pure ch_total) h env
  rw [both_run, both_run] at run
  let σ := answerEnv (env.snoc five) findBoth answers
  have hb : mrun (choiceModel false ch) returnBothDerivation σ =
      pure ((σ 1, σ 0) : CVal Unit FindOp pairTy) := by
    change (mrun _ (varDerivation 1 rfl) σ >>= fun x =>
      mrun _ (varDerivation 0 rfl) σ >>= fun y => pure (x, y)) = _
    rw [SumPayloadProofs.mrun_var, SumPayloadProofs.mrun_var]
    erw [pure_bind, pure_bind]
    rfl
  have ht : mrun (choiceModel false ch) returnFirstTwiceDerivation σ =
      pure ((σ 1, σ 1) : CVal Unit FindOp pairTy) := by
    change (mrun _ (varDerivation 1 rfl) σ >>= fun x =>
      mrun _ (varDerivation 1 rfl) σ >>= fun y => pure (x, y)) = _
    rw [SumPayloadProofs.mrun_var]
    erw [pure_bind, pure_bind]
    rfl
  have values := hb.symm.trans (run.trans ht)
  have pairs := pure_inj values
  have codes : (Sum.inl (Code.input 5 : Code FindOp) : CVal Unit FindOp ansTy) =
      Sum.inl (Code.input 6 : Code FindOp) := (Prod.mk.inj pairs).2
  cases codes

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveMixed.Example.ExampleProofs
