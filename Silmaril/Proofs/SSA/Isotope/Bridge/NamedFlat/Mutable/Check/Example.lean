module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Check.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Check.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Valid.Example.Thms

/-! # Proofs: injection writes checked from the source -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.Bridge.NamedFlat.CheckExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open LambdaSSA.Acyclic.FlatLetCase.ForwardExample (QOp exitD)
open ObserveExample (N)
open RegisterExample (Reg loopBlock loopR injBlock injR injBadR freshR exits names loopG injG loopR_accepted')

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

theorem injR_accepted : compile injR exits names = some injG := by
  have h : ∃ g, compile injR exits names = some g ∧ g.entry = injG.entry ∧ ∀ j, g.block j = injG.block j :=
    ⟨_, rfl, rfl, fun j => by fin_cases j; rfl⟩
  obtain ⟨g, hg, he, hb⟩ := h
  have e : g = injG := by
    cases g
    simp only at he hb
    simp only [injG, he]
    congr 1
    funext j
    exact hb j
  rw [hg, e]

/-- **`injR` is checked from the source**: `inl ()` against `r : unit + unit`. -/
theorem inj_checked : regTypedD injR exits (N 7) UU exitD (fun _ => none) = true := by decide

/-- **A mismatched payload is rejected**: `inl y` with `y : unit + unit`
against the left summand `unit`. -/
theorem injBad_rejected : regTypedD injBadR exits (N 7) UU exitD (fun _ => none) = false := by decide

/-- **A fresh injected binder needs an explicit annotation.** -/
theorem fresh_needs_annotation :
    regTypedD freshR exits (N 7) UU exitD (fun _ => none) = false ∧
      regTypedD freshR exits (N 7) UU exitD (fun x => if x = N 3 then some UU else none) = true := by
  decide

/-- Without declarations, synthesis alone still rejects `injR` (#8242). -/
theorem inj_not_synthesized : regTyped injR exits (N 7) UU exitD = false := by decide

def injS : RegSource Reg Reg QOp injR (N 7) where
  hone := rfl
  hregs := rfl
  hparam := by decide
  entryLabel := N 0
  entryBlock := injBlock
  hentry := rfl
  hlookup := rfl

def loopS : RegSource Reg Reg QOp loopR (N 7) where
  hone := rfl
  hregs := rfl
  hparam := by decide
  entryLabel := N 0
  entryBlock := loopBlock
  hentry := rfl
  hlookup := rfl

theorem loop_checked : regTypedD loopR exits (N 7) UU exitD (fun _ => none) = true := by decide

open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

local notation "PE" => packedExitType (List.ofFn exitD)

theorem visible : ∀ f : QOp, ¬ IsPure false f := fun f hf => by
  cases f
  exact absurd hf (by simp [IsPure, instrEff, HasEff.eff])

/-- **The compiled iff for the injection write**, from the sources alone. -/
theorem inj_loop_iff
    (hg : LambdaSSA.Region.HasType ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc UU).toList injG.erase
      (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc UU).toList loopG.erase
      (List.ofFn exitD)) :
    RepairedRegionValidity (false : Bool) hg hg' ↔ ∀ ch, ChoiceTotal false ch →
      ∀ ρ : BoundEnv (CVal Unit QOp) ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc UU),
      ∀ store store' : Reg → Value (ULift.{1} (RAtom Unit QOp)),
        (encEnv ρ 0).map ULift.up = store (N 7) → (encEnv ρ 0).map ULift.up = store' (N 7) →
        choiceObs false ch injR exits store PE = choiceObs false ch loopR exits store' PE :=
  RegSource.compiledRegionValidity_iff_choiceObs_checked visible injS loopS (.coprod .unit .unit) _ _ inj_checked
    loop_checked injR_accepted loopR_accepted' hg hg'

end Silmaril.Isotope.Bridge.NamedFlat.CheckExample
