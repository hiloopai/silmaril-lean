module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Source.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Valid.Example.Thms

/-! # Proofs: source transport on a written and an unwritten register -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.Bridge.NamedFlat.SourceExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open LambdaSSA.Acyclic.FlatLetCase.ForwardExample (QOp exitD)
open ObserveExample (N)
open RegisterExample (Reg loopBlock loopR staleBlock staleR exits names loopG staleG loopR_accepted'
  staleR_accepted')

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

/-- **The written loop as a one-register source.** -/
def loopS : RegSource Reg Reg QOp loopR (N 7) where
  hone := rfl
  hregs := rfl
  hparam := by decide
  entryLabel := N 0
  entryBlock := loopBlock
  hentry := rfl
  hlookup := rfl

/-- **The unwritten variant as a one-register source.** -/
def staleS : RegSource Reg Reg QOp staleR (N 7) where
  hone := rfl
  hregs := rfl
  hparam := by decide
  entryLabel := N 0
  entryBlock := staleBlock
  hentry := rfl
  hlookup := rfl

theorem loop_prefix : ∀ j, prefixOneRequest (loopG.block j) = true :=
  compile_prefixOneRequest' loopR exits names loopR_accepted' loopS.hone

theorem stale_prefix : ∀ j, prefixOneRequest (staleG.block j) = true :=
  compile_prefixOneRequest' staleR exits names staleR_accepted' staleS.hone

theorem loop_entry : ∃ i : Fin (CFG.Cyclic.Versioning.compile loopR).blocks.length,
    loopG.entry = .br (Fin.castAdd exits.length i) (.pair .unit (.pair (.bv 0) .unit)) :=
  compile_entry' loopS exits loopR_accepted'

theorem stale_entry : ∃ i : Fin (CFG.Cyclic.Versioning.compile staleR).blocks.length,
    staleG.entry = .br (Fin.castAdd exits.length i) (.pair .unit (.pair (.bv 0) .unit)) :=
  compile_entry' staleS exits staleR_accepted'

open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

local notation "PE" => packedExitType (List.ofFn exitD)

theorem visible : ∀ f : QOp, ¬ IsPure false f := fun f hf => by
  cases f
  exact absurd hf (by simp [IsPure, instrEff, HasEff.eff])

/-- **The iff from the sources**: prefix rows and entries are transported;
only the rows' typing is checked on the compiled tables. -/
theorem loop_stale_iff
    (hg : LambdaSSA.Region.HasType ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc UU).toList loopG.erase
      (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc UU).toList staleG.erase
      (List.ofFn exitD)) :
    RepairedRegionValidity (false : Bool) hg hg' ↔ ∀ ch, ChoiceTotal false ch →
      ∀ ρ : BoundEnv (CVal Unit QOp) ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc UU),
      ∀ store store' : Reg → Value (ULift.{1} (RAtom Unit QOp)),
        (encEnv ρ 0).map ULift.up = store (N 7) → (encEnv ρ 0).map ULift.up = store' (N 7) →
        choiceObs false ch loopR exits store PE = choiceObs false ch staleR exits store' PE :=
  RegSource.compiledRegionValidity_iff_choiceObs visible loopS staleS (.coprod .unit .unit) loopR_accepted'
    staleR_accepted' (fun j => by fin_cases j; rfl) (fun j => by fin_cases j; rfl) hg hg'

end Silmaril.Isotope.Bridge.NamedFlat.SourceExample
