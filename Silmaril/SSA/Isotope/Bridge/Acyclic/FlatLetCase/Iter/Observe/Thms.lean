module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ReplyQuery.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumPayload.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Category.Model.LocallySmallValidity.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe

/-! # Valid LetIter equations hold in every admissible choice model

- `irun_eq_of_valid`: repaired validity (`RepairedLocallySmallValidity pe`)
  of two exact LetIter derivations, loops included, gives equal typed runs
  `irun M` in every code-valued instruction model whose declared-pure
  primitives are functions. The proof applies validity to the existing
  Kleisli model of the lawful Elgot monad `CObs α Φ`
  (`typingCoherent_ofType`, identity tensor comparisons) and reads the arrows
  back with `denoteOfType_eq`. Iteration is that monad's Elgot iteration, so
  the uniformity and effect-sensitive laws are the model's own, not premises.
- `irun_choice_eq_of_valid`, `irun_choice_eq_of_abortEquiv`: the same for
  the choice models `choiceModel pe ch` of total choices, from validity or from
  LetIter `AbortEquiv` (`abortEquiv_iff_repairedLocallySmallValidity`).

This direction is soundness only. Reflection is not claimed.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs Choice ChoiceTotal choiceModel)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer
open LetIter.Semantics.Categorical.Syntactic (RepairedLocallySmallValidity)
open Silmaril.Isotope.Semantics (BoundEnv)

variable {α Φ ε : Type} [DecidableEq α] [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
  {n : Nat} {β : BoundCtx (Ty α) n} {a b : ITm Empty Φ n} {A : Ty α}

theorem irun_eq_of_valid {M : Isotope.Semantics.InstructionModel (CVal α Φ) Φ (CObs α Φ)}
    (hpure : ∀ f, IsPure pe f → ∃ g : CVal α Φ (instrSrc (τ := Ty α) f) →
      CVal α Φ (instrTrg (τ := Ty α) f), ∀ x, M.eval f x = pure (g x))
    {da : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β a A} {db : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β b A}
    (h : RepairedLocallySmallValidity pe da db) (ρ : BoundEnv (CVal α Φ) β) :
    irun M da ρ = irun M db ρ :=
  irun_eq_of_valid_proof hpure h ρ

theorem irun_choice_eq_of_valid {ch : Choice α Φ} (htot : ChoiceTotal pe ch)
    {da : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β a A} {db : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β b A}
    (h : RepairedLocallySmallValidity pe da db) (ρ : BoundEnv (CVal α Φ) β) :
    irun (choiceModel pe ch) da ρ = irun (choiceModel pe ch) db ρ :=
  irun_eq_of_valid (LetCase.Structural.Finite.Stop.PureAtom.SumPayload.choice_pure htot) h ρ

theorem irun_choice_eq_of_abortEquiv {ch : Choice α Φ} (htot : ChoiceTotal pe ch)
    (da : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β a A) (db : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β b A)
    (h : LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) β a b A)
    (ρ : BoundEnv (CVal α Φ) β) :
    irun (choiceModel pe ch) da ρ = irun (choiceModel pe ch) db ρ :=
  irun_choice_eq_of_valid htot
    ((LetIter.Semantics.Categorical.Syntactic.abortEquiv_iff_repairedLocallySmallValidity pe da db).mp h) ρ

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
