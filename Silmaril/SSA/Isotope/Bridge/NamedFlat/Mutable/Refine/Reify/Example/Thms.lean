module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Reify.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Reify.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Reify.Example

/-! # A reified witness for a refinement that lockstep rejects

- `two_loop_not_lockstep'`: the literal lockstep check rejects
  `twoR ⊑ loopR`.
- `choiceObs_two'`, `choiceObs_loop'`: the actual lowered trees. Both request
  twice at `()` and exit with the second reply: `twoR` with `lo`, `loopR`
  with `hi`. The tree of `loopR` runs through its silent entry, its counting
  case and its silent row.
- `two_realizes'`: the four-state machine `twoM` realizes the `lo` tree at
  `lo` and the `hi` tree at `hi`. Its second state branches on the reply.
- The checks are decided: the reified readings (`loS`, `hiS`), the typing
  and the compiler acceptance of all four tables, and the projection
  fragment (`two_hyps'`).
- `two_loop_ordered'`: **`twoR ⊑ loopR` in ordered compiled validity**,
  through the reified witness (`orderedRegionValidity_of_machine'`).
- `loop_two_not_ordered'`: the reverse is refuted (`hi ≤ lo` fails).
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.ReifyExample

open Silmaril.SSA.LambdaRTL
open ObserveExample (N)
open LambdaSSA.Region (packedExitType)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs)
open Morphism.SSAIter (OrderedRegionValidity)

theorem two_loop_not_lockstep' : RTLRefines le twoR loopR = false := two_loop_not_lockstep

theorem le_sig' : LabelSig (α := Unit) le := le_sig

theorem two_typed' : argsTypedD twoR exits [] ptys exitD ann = true := two_typed
theorem loop_typed' : argsTypedD loopR exits [] ptys exitD ann = true := loop_typed
theorem lo_typed' : argsTypedD loR exits [] ptys exitD ann = true := lo_typed
theorem hi_typed' : argsTypedD hiR exits [] ptys exitD ann = true := hi_typed

theorem two_hyps' : ReifyHyps QL (false : Bool) exits exitD Ty.unit twoLab := two_hyps

theorem two_realizes' (rd : LePair le → QL) (f : QL) (hf : rd loHi = f) : Realizes twoM rd (twoTree f) :=
  two_realizes rd f hf

/-- The actual tree of `twoR`, from the unit entry argument. -/
theorem choiceObs_two' (ch : Choice Unit QL) (store : Reg → _root_.Silmaril.Isotope.Value (ULift.{1} (RAtom Unit QL)))
    (hv : store (N 10) = .unit) (D : Ty Unit) :
    choiceObs (false : Bool) ch twoR exits store D = obs D (twoTree .lo 0) :=
  choiceObs_two ch store hv D

/-- The actual tree of `loopR`. -/
theorem choiceObs_loop' (ch : Choice Unit QL) (store : Reg → _root_.Silmaril.Isotope.Value (ULift.{1} (RAtom Unit QL)))
    (D : Ty Unit) : choiceObs (false : Bool) ch loopR exits store D = obs D (twoTree .hi 0) :=
  choiceObs_loop ch store D

/-- **`twoR ⊑ loopR` in ordered compiled validity**, through the reified
witness, although lockstep rejects it. -/
theorem two_loop_ordered'
    {gP : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile twoR).blocks.length exits.length
      ((entryIns (N 10) Ty.unit ([] : List (Reg × Ty Unit))).map Prod.fst).length}
    {gQ : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile loopR).blocks.length exits.length
      ((entryIns (N 10) Ty.unit ([] : List (Reg × Ty Unit))).map Prod.fst).length}
    (accP : compile twoR exits (fun i => ((entryIns (N 10) Ty.unit ([] : List (Reg × Ty Unit))).map Prod.fst)[i]) = some gP)
    (accQ : compile loopR exits (fun i => ((entryIns (N 10) Ty.unit ([] : List (Reg × Ty Unit))).map Prod.fst)[i]) = some gQ) :
    OrderedRegionValidity (false : Bool) (labelRel le) (twoS.compiled_hasType' (ptys := ptys) (P := Ty.unit) rfl two_typed' accP)
      (loopS.compiled_hasType' (ptys := ptys) (P := Ty.unit) rfl loop_typed' accQ) :=
  two_loop_ordered accP accQ

/-- **The reverse is refuted.** -/
theorem loop_two_not_ordered'
    {gP : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile twoR).blocks.length exits.length
      ((entryIns (N 10) Ty.unit ([] : List (Reg × Ty Unit))).map Prod.fst).length}
    {gQ : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile loopR).blocks.length exits.length
      ((entryIns (N 10) Ty.unit ([] : List (Reg × Ty Unit))).map Prod.fst).length}
    (accP : compile twoR exits (fun i => ((entryIns (N 10) Ty.unit ([] : List (Reg × Ty Unit))).map Prod.fst)[i]) = some gP)
    (accQ : compile loopR exits (fun i => ((entryIns (N 10) Ty.unit ([] : List (Reg × Ty Unit))).map Prod.fst)[i]) = some gQ) :
    ¬ OrderedRegionValidity (false : Bool) (labelRel le) (loopS.compiled_hasType' (ptys := ptys) (P := Ty.unit) rfl loop_typed' accQ)
      (twoS.compiled_hasType' (ptys := ptys) (P := Ty.unit) rfl two_typed' accP) :=
  loop_two_not_ordered accP accQ

theorem two_accepted' : (compile twoR exits (fun i : Fin ((entryIns (N 10) Ty.unit ([] : List (Reg × Ty Unit))).map
    Prod.fst).length => ((entryIns (N 10) Ty.unit ([] : List (Reg × Ty Unit))).map Prod.fst)[i])).isSome = true :=
  two_accepted
theorem loop_accepted' : (compile loopR exits (fun i : Fin ((entryIns (N 10) Ty.unit ([] : List (Reg × Ty Unit))).map
    Prod.fst).length => ((entryIns (N 10) Ty.unit ([] : List (Reg × Ty Unit))).map Prod.fst)[i])).isSome = true :=
  loop_accepted

end Silmaril.Isotope.Bridge.NamedFlat.ReifyExample
