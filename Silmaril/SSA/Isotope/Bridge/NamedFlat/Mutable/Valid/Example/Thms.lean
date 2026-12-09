module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Valid.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Valid.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe.Next.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Valid.Example

/-! # Regression: a Boolean register written before a backedge

**Versioning, audited** (`loopR_accepted'`, `staleR_accepted'`). The compiler
produces exactly `loopG` and `staleG`:
- the entry packs the initial store value of `r` into the packet;
- the row unpacks it and requests at the current version;
- in `loopG`, the written version `r' := y` is what the backedge carries;
- the `inl` reply leaves through the second ordered exit, label `2`.

Both rows are prefixed one-request blocks. Both tables are source-checked
(`RegTable`): the witnesses are computed by `Body.check?`.

**The iff** (`loop_stale_iff'`). Compiled region validity of the two
versioned compilations holds iff the actual mutable RTL runs have equal typed
weak observations, under every total choice, initial value of `r`, and
stores holding it.

**The write matters** (`loop_ne_stale'`). From `r = inl ()`, under any
choice:
- both runs first ask `query(inl ())`;
- after the reply `inr ()`, `loopR` has written `r := inr ()` and asks
  `query(inr ())`;
- `staleR` asks `query(inl ())` again.

So the actual mutable runs differ, and so do the versioned regions
(`loopG_ne_staleG'`). The register is not reset between blocks.

**Rejection, observationally** (`choiceObs_loop_ne_stale'`,
`loop_stale_invalid'`). The bounded witness is the history "one completed
event `query(inl ()) ↦ inr ()`, then pending at `query(inr ())`". It is in
the typed weak observations of `loopR` from `r = inl ()`, under any choice,
but not in those of `staleR`, whose history after the same event is pending
at `query(inl ())`. This is the two-exchange separation
`obs_ne_of_next_pending`. Through the compiled iff, it refutes compiled
region validity of the two versioned elaborations. The refutation goes
through observations, not through inequality of trees or syntax.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.RegisterExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open LambdaSSA.Acyclic.FlatLetCase.ForwardExample (QOp exitD)
open ObserveExample (N)
open LambdaSSA.Region (packedExitType)
open LambdaSSA.Semantics.Interaction (region)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv choicePrimitive)

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)
local notation "PE" => packedExitType (List.ofFn exitD)

theorem loopR_accepted' : compile loopR exits names = some loopG := loopR_accepted
theorem staleR_accepted' : compile staleR exits names = some staleG := staleR_accepted

/-- **The compiled iff, instantiated.** -/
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

/-- **The write changes the next request operand.** -/
theorem loop_ne_stale' (ch : Choice Unit QOp) (store : Reg → Value (ULift.{1} (RAtom Unit QOp)))
    (hs : store (N 7) = .inl .unit) :
    choiceRun (false : Bool) ch loopR exits store ≠ choiceRun (false : Bool) ch staleR exits store :=
  loop_ne_stale ch store hs

/-- **The versioned compilations have different runs.** -/
theorem loopG_ne_staleG' (ch : Choice Unit QOp) :
    region (choicePrimitive (false : Bool) ch) (fun _ => .inl .unit) loopG.erase ≠
      region (choicePrimitive (false : Bool) ch) (fun _ => .inl .unit) staleG.erase :=
  loopG_ne_staleG ch

/-- **The typed weak observations differ** from `r = inl ()`. -/
theorem choiceObs_loop_ne_stale' (ch : Choice Unit QOp) :
    choiceObs (false : Bool) ch loopR exits (fun _ => .inl .unit) PE ≠
      choiceObs (false : Bool) ch staleR exits (fun _ => .inl .unit) PE :=
  choiceObs_loop_ne_stale ch

/-- **The written loop and its stale variant are not compiled-valid.** -/
theorem loop_stale_invalid'
    (hg : LambdaSSA.Region.HasType ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc UU).toList loopG.erase
      (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc UU).toList staleG.erase
      (List.ofFn exitD)) :
    ¬ RepairedRegionValidity (false : Bool) hg hg' :=
  loop_stale_invalid hg hg'

end Silmaril.Isotope.Bridge.NamedFlat.RegisterExample
