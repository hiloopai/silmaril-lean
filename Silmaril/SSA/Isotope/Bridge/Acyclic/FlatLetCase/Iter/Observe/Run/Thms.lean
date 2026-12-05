module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Run.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ReplyQuery.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Run.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Run

/-! # Raw LetIter runs have the typed runs' histories, loops included

For a total choice `ch` and the raw choice primitive `choicePrimitive pe ch`:

- `irun_cps`: by induction on an exact LetIter derivation, at environments
  that encode a typed one, the raw run `runTm` bound to a raw continuation that
  agrees with a typed one on encoded typed results has exactly the typed
  finite histories (`RawChoice.obs`) of the typed run `irun (choiceModel pe ch)`
  bound to the typed continuation.
- `irun_obs`: with trivial continuations, at `encEnv ρ`, the raw run's typed
  histories are the typed run's outcomes, completed and pending.

No certificate, ranking or unrolling bound is assumed. The `iter` case
compares the actual weak interaction-tree iterator with the actual Elgot
iteration of `CObs` (its least fixed point). Both sides are characterized by
their finite unrollings: a finite trace of `iterate f a >>= k` is a trace of
some `unroll f n a >>= k` (via `iterate_naturality` and the resumption
runs of `out (resume f t)`), and an outcome of `iter G x >>= g` is one of
some `unrollT G n x >>= g` (the least-fixed-point iterates). The unrollings
agree level by level by induction on `n`, from the loop body's agreement.

Divergence convention (that of `RawChoice.obs`): completed returns and
finite pending prefixes. Infinite visible runs are witnessed by their
pending prefixes, and silent divergence contributes nothing.

Only the primitives `choicePrimitive pe ch` of total choices are covered.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LambdaSSA.Semantics (Env)
open LambdaSSA.Semantics.Interaction (Event)
open Silmaril.Isotope.Semantics (encodeValue BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs Choice ChoiceTotal choiceModel)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive Agree encEnv)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {ch : Choice α Φ}

theorem irun_cps (htot : ChoiceTotal pe ch) {n : Nat} {β : BoundCtx (Ty α) n} {t : ITm Empty Φ n}
    {A : Ty α} (d : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β t A) (env : Env (RAtom α Φ))
    (ρ : BoundEnv (CVal α Φ) β) (h : Agree env ρ) {B : Ty α}
    (k : _root_.Silmaril.Isotope.Value (RAtom α Φ) →
      Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ)))
    (g : CVal α Φ A → CObs α Φ (CVal α Φ B)) (hk : ∀ v, obs B (k (encodeValue _ A v)) = (g v).outcomes) :
    obs B ((runTm (choicePrimitive pe ch) env t >>= k :
      Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ)))) =
        (irun (choiceModel pe ch) d ρ >>= g).outcomes :=
  irun_cps_proof htot d env ρ h k g hk

theorem irun_obs (htot : ChoiceTotal pe ch) {n : Nat} {β : BoundCtx (Ty α) n} {t : ITm Empty Φ n}
    {A : Ty α} (d : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β t A) (ρ : BoundEnv (CVal α Φ) β) :
    obs A (runTm (choicePrimitive pe ch) (encEnv ρ) t) = (irun (choiceModel pe ch) d ρ).outcomes :=
  irun_obs_proof htot d ρ

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
