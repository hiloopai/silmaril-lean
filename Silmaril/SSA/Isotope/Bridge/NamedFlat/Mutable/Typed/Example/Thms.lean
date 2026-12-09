module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Typed.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Typed.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Valid.Example.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Typed.Example

/-! # Regression: the typed fragment on written, unwritten and injection writes

- `loop_typed'`: the written `loopR` (`y := query(r); r := y; …`) is typed.
  The request reads `r : unit + unit`, the reply `y` has the same type, and
  the write `r := y` is a variable. The backedge carries `()` while `r` is
  initialized, and the exit carries `()`.
- `stale_typed'`: the unwritten `staleR` is typed.
- `inj_not_typed'`: `injR`, which writes the constant `r := inl ()`, is not.
  Its injection carries no annotation.
- `loop_stale_iff'`: so the compiled iff for `loopR` and `staleR` follows
  from the sources, with the rows' typing witnesses built by the
  preservation theorems instead of by `Body.check?`.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.TypedExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open LambdaSSA.Acyclic.FlatLetCase.ForwardExample (QOp exitD)
open ObserveExample (N)
open RegisterExample (Reg loopR staleR injR exits loopG staleG)
open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)
local notation "PE" => packedExitType (List.ofFn exitD)

theorem loop_typed' : regTyped loopR exits (N 7) UU exitD = true := loop_typed
theorem stale_typed' : regTyped staleR exits (N 7) UU exitD = true := stale_typed
theorem inj_not_typed' : regTyped injR exits (N 7) UU exitD = false := inj_not_typed

/-- **The compiled iff from typed sources.** -/
theorem loop_stale_iff'
    (hg : LambdaSSA.Region.HasType ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc UU).toList loopG.erase
      (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc UU).toList staleG.erase
      (List.ofFn exitD)) :
    RepairedRegionValidity (false : Bool) hg hg' ↔ ∀ ch, ChoiceTotal false ch →
      ∀ ρ : BoundEnv (CVal Unit QOp) ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc UU),
      ∀ store store' : Reg → Value (ULift.{1} (RAtom Unit QOp)),
        (encEnv ρ 0).map ULift.up = store (N 7) → (encEnv ρ 0).map ULift.up = store' (N 7) →
        choiceObs false ch loopR exits store PE = choiceObs false ch staleR exits store' PE :=
  loop_stale_iff hg hg'

end Silmaril.Isotope.Bridge.NamedFlat.TypedExample
