module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Local.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Local.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Extract.Example.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Local.Example

/-! # A repeated identical request with distinguishable replies

`firstR` and `lastR` make the same request `q((p, p))` twice and differ only
in which reply they exit with.

- `choiceObs_rep'`: the actual lowered tree of each table. It requests
  `q((p, p))`, then requests `q((p, p))` again, then exits with the first
  (`a`) or the second (`w`) reply.
- `not_obsLe_rep'`: neither table is observation-below the other, from
  `p = a = inl ()`. The proof uses the local extraction twice
  (`obsLe_succ'`), at replies `inl ()` and then `inr ()`. Then `obsLe_exit'`
  forces equal exits, which differ.
- `first_last_not_ordered'`, `last_first_not_ordered'`: both directions are
  refuted in ordered compiled validity.

A model that answers a request as a function of the request alone gives
both tables the same exits. These observations do not.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.RefineExample.Repeat

open Silmaril.SSA.LambdaRTL
open ObserveExample (N)
open LambdaSSA.Region (packedExitType packedExitValue)
open LetCase.Structural.Finite.Stop.PureAtom (Choice)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs)
open Silmaril.Elgot.ITree (Tree vis)
open LambdaSSA.Semantics.Interaction (Event)
open Morphism.SSAIter (OrderedRegionValidity)

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)
local notation "PE" => packedExitType (List.ofFn exitD)

/-- The actual lowered tree of `repTable r`. -/
theorem choiceObs_rep' (ch : Choice Unit QR) (r : Reg) (hr : r = N 7 ∨ r = N 3)
    (store : Reg → Value (ULift.{1} (RAtom Unit QR))) (D : Ty Unit) :
    choiceObs (false : Bool) ch (repTable r) exits store D =
      obs D (vis (Event.call QR.q ((Value.pair (store (N 10)) (store (N 10))).map ULift.down)) fun y =>
        vis (Event.call QR.q ((Value.pair (store (N 10)) (store (N 10))).map ULift.down)) fun w =>
          (pure (packedExitValue 0 (if r = N 7 then y else w)) :
            Tree (Event QR (RAtom Unit QR)) (Value (RAtom Unit QR)))) :=
  choiceObs_rep ch r hr store D

/-- **The two tables are incomparable** in the observation order. -/
theorem not_obsLe_rep' (ch : Choice Unit QR) {r r' : Reg} (hr : r = N 7 ∨ r = N 3) (hr' : r' = N 7 ∨ r' = N 3)
    (hne : r ≠ r') :
    ¬ ObsLe le (choiceObs (false : Bool) ch (repTable r) exits allInl PE)
      (choiceObs (false : Bool) ch (repTable r') exits allInl PE) :=
  not_obsLe_rep ch hr hr' hne

def firstS' : SilentExitSource Reg Reg QR firstR regs (N 10) (fun _ => 0) (fun _ => false) := firstS
def lastS' : SilentExitSource Reg Reg QR lastR regs (N 10) (fun _ => 0) (fun _ => false) := lastS
theorem first_typed' : argsTypedD firstR exits regs ptys exitD (fun _ => none) = true := first_typed
theorem last_typed' : argsTypedD lastR exits regs ptys exitD (fun _ => none) = true := last_typed

theorem firstR_accepted' :
    (compile firstR exits (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true :=
  firstR_accepted
theorem lastR_accepted' :
    (compile lastR exits (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true :=
  lastR_accepted

/-- **`firstR` is not below `lastR`** in ordered compiled validity. -/
theorem first_last_not_ordered'
    {gF : LambdaSSA.FiniteCFG QR (CFG.Cyclic.Versioning.compile firstR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {gL : LambdaSSA.FiniteCFG QR (CFG.Cyclic.Versioning.compile lastR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accF : compile firstR exits (fun i => (ins.map Prod.fst)[i]) = some gF)
    (accL : compile lastR exits (fun i => (ins.map Prod.fst)[i]) = some gL) :
    ¬ OrderedRegionValidity (false : Bool) (labelRel le)
      (firstS'.compiled_hasType' (ptys := ptys) rfl first_typed' accF)
      (lastS'.compiled_hasType' (ptys := ptys) rfl last_typed' accL) :=
  first_last_not_ordered accF accL

/-- **`lastR` is not below `firstR`** in ordered compiled validity. -/
theorem last_first_not_ordered'
    {gF : LambdaSSA.FiniteCFG QR (CFG.Cyclic.Versioning.compile firstR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {gL : LambdaSSA.FiniteCFG QR (CFG.Cyclic.Versioning.compile lastR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accF : compile firstR exits (fun i => (ins.map Prod.fst)[i]) = some gF)
    (accL : compile lastR exits (fun i => (ins.map Prod.fst)[i]) = some gL) :
    ¬ OrderedRegionValidity (false : Bool) (labelRel le)
      (lastS'.compiled_hasType' (ptys := ptys) rfl last_typed' accL)
      (firstS'.compiled_hasType' (ptys := ptys) rfl first_typed' accF) :=
  last_first_not_ordered accF accL

end Silmaril.Isotope.Bridge.NamedFlat.RefineExample.Repeat
