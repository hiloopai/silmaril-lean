module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Source.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Valid.Example.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Source.Example

/-! # Regression: source transport on a written and an unwritten register

Two `RegSource`s, with every layout assumption checked on the source:
- `loopR` writes `r := y` before its backedge;
- `staleR` never writes `r`.

For both, the source checks are:
- one request per block;
- register support `[r]`;
- `r` is not a block parameter;
- the entry is `br A ()`.

The transport then gives:
- every row of the versioned elaboration is prefixed one-request
  (`loop_prefix'`, `stale_prefix'`);
- the entry jumps to a row with the argument `((), (bv 0, ()))`
  (`loop_entry'`, `stale_entry'`);
- the compiled iff (`loop_stale_iff'`). Only the rows' `Body.check?`
  typing is checked on the compiled tables.

These agree with #8227's hand-checked `RegTable`s.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.SourceExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open LambdaSSA.Acyclic.FlatLetCase.ForwardExample (QOp exitD)
open ObserveExample (N)
open RegisterExample (Reg loopR staleR exits loopG staleG)
open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)
local notation "PE" => packedExitType (List.ofFn exitD)

theorem loop_prefix' : ∀ j, prefixOneRequest (loopG.block j) = true := loop_prefix
theorem stale_prefix' : ∀ j, prefixOneRequest (staleG.block j) = true := stale_prefix

theorem loop_entry' : ∃ i : Fin (CFG.Cyclic.Versioning.compile loopR).blocks.length,
    loopG.entry = .br (Fin.castAdd exits.length i) (.pair .unit (.pair (.bv 0) .unit)) := loop_entry

theorem stale_entry' : ∃ i : Fin (CFG.Cyclic.Versioning.compile staleR).blocks.length,
    staleG.entry = .br (Fin.castAdd exits.length i) (.pair .unit (.pair (.bv 0) .unit)) := stale_entry

/-- **The compiled iff from the sources.** -/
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

end Silmaril.Isotope.Bridge.NamedFlat.SourceExample
