module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Typed.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Typed.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Valid.Example.Thms

/-! # Proofs: the typed fragment on written, unwritten and injection writes -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.Bridge.NamedFlat.TypedExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open LambdaSSA.Acyclic.FlatLetCase.ForwardExample (QOp exitD)
open ObserveExample (N)
open RegisterExample (Reg loopBlock loopR staleBlock staleR injR exits loopG staleG loopR_accepted'
  staleR_accepted')

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

/-- The written loop is in the typed fragment. -/
theorem loop_typed : regTyped loopR exits (N 7) UU exitD = true := by decide

/-- The unwritten variant is in the typed fragment. -/
theorem stale_typed : regTyped staleR exits (N 7) UU exitD = true := by decide

/-- A constant injection write is outside it. -/
theorem inj_not_typed : regTyped injR exits (N 7) UU exitD = false := by decide

def loopS : RegSource Reg Reg QOp loopR (N 7) where
  hone := rfl
  hregs := rfl
  hparam := by decide
  entryLabel := N 0
  entryBlock := loopBlock
  hentry := rfl
  hlookup := rfl

def staleS : RegSource Reg Reg QOp staleR (N 7) where
  hone := rfl
  hregs := rfl
  hparam := by decide
  entryLabel := N 0
  entryBlock := staleBlock
  hentry := rfl
  hlookup := rfl

open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

local notation "PE" => packedExitType (List.ofFn exitD)

theorem visible : ∀ f : QOp, ¬ IsPure false f := fun f hf => by
  cases f
  exact absurd hf (by simp [IsPure, instrEff, HasEff.eff])

/-- **The compiled iff from typed sources**, with no checker on the
compiled tables. -/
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
  RegSource.compiledRegionValidity_iff_choiceObs_typed visible loopS staleS (.coprod .unit .unit) loop_typed
    stale_typed loopR_accepted' staleR_accepted' hg hg'

end Silmaril.Isotope.Bridge.NamedFlat.TypedExample
