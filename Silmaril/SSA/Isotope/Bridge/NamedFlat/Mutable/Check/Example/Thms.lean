module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Check.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Check.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Valid.Example.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Check.Example

/-! # Regression: injection writes checked from the source

- `injR_accepted'`: the elaborator emits the unannotated `inl ()`, and the
  output is exactly `injG`. The written injection is what the backedge
  carries.
- `inj_checked'`: `r := inl ()` checks against the declared
  `r : unit + unit`. Its payload `()` has the left summand's type.
- `injBad_rejected'`: `r := inl y`, with `y : unit + unit`, is rejected. Its
  payload does not have the left summand's type.
- `fresh_needs_annotation'`: a fresh binder `t := inl ()` is rejected without
  an annotation, and accepted with `t : unit + unit`.
- `inj_not_synthesized'`: synthesis alone (#8242's `regTyped`) still rejects
  `injR`.
- `inj_loop_iff'`: the compiled iff for `injR` and `loopR`, from the sources
  alone.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.CheckExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open LambdaSSA.Acyclic.FlatLetCase.ForwardExample (QOp exitD)
open ObserveExample (N)
open RegisterExample (Reg loopR injR injBadR freshR exits names loopG injG)
open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)
local notation "PE" => packedExitType (List.ofFn exitD)

theorem injR_accepted' : compile injR exits names = some injG := injR_accepted
theorem inj_checked' : regTypedD injR exits (N 7) UU exitD (fun _ => none) = true := inj_checked
theorem injBad_rejected' : regTypedD injBadR exits (N 7) UU exitD (fun _ => none) = false := injBad_rejected
theorem fresh_needs_annotation' :
    regTypedD freshR exits (N 7) UU exitD (fun _ => none) = false ∧
      regTypedD freshR exits (N 7) UU exitD (fun x => if x = N 3 then some UU else none) = true :=
  fresh_needs_annotation
theorem inj_not_synthesized' : regTyped injR exits (N 7) UU exitD = false := inj_not_synthesized

/-- **The compiled iff for the injection write.** -/
theorem inj_loop_iff'
    (hg : LambdaSSA.Region.HasType ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc UU).toList injG.erase
      (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc UU).toList loopG.erase
      (List.ofFn exitD)) :
    RepairedRegionValidity (false : Bool) hg hg' ↔ ∀ ch, ChoiceTotal false ch →
      ∀ ρ : BoundEnv (CVal Unit QOp) ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc UU),
      ∀ store store' : Reg → Value (ULift.{1} (RAtom Unit QOp)),
        (encEnv ρ 0).map ULift.up = store (N 7) → (encEnv ρ 0).map ULift.up = store' (N 7) →
        choiceObs false ch injR exits store PE = choiceObs false ch loopR exits store' PE :=
  inj_loop_iff hg hg'

end Silmaril.Isotope.Bridge.NamedFlat.CheckExample
