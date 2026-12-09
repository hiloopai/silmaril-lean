module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Paired.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Paired.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Extract.Example.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Paired.Example

/-! # Regression: a refinement that the literal lockstep check rejects

- `fwd_not_lockstep'`: #8415's `RTLRefines` rejects `fwdR ⊑ hiR`, and even
  `fwdR ⊑ loR`. `fwdR` has other block labels, the other block order, and
  pure forwarding inside row `A`.
- `pairR_lo'`, `pairR_hi'`: the paired table over related label pairs reads
  as `loR` and as `hiR`.
- `choiceObs_fwd_lo'`: `fwdR` and `loR` have equal actual observations from
  any two stores agreeing on the inputs. Both runs are the same two-request
  tree.
- `fwd_lo_valid'`: hence `fwdR` is compiled-valid against `loR`, by the
  existing equality converse (`SilentExitSource.compiledRegionValidity_iff_choiceObs`).
- `fwd_hi_ordered'`: **`fwdR ⊑ hiR` in ordered compiled validity**, by
  `orderedRegionValidity_of_pairedTable'` with `pairR`.
- `hi_fwd_not_ordered'`: the reverse is refuted categorically, by #8429's
  extraction.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.RefineExample

open Silmaril.SSA.LambdaRTL
open ObserveExample (N)
open LetCase.Structural.Finite.Stop.PureAtom (Choice)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom)
open Morphism.SSAIter (OrderedRegionValidity)
open LambdaSSA.Acyclic.FlatLetCase (RepairedRegionValidity)

theorem fwd_not_lockstep' : RTLRefines le fwdR hiR = false ∧ RTLRefines le fwdR loR = false := fwd_not_lockstep
theorem pairR_lo' : pairR.mapOp LePair.lo = loR := pairR_lo
theorem pairR_hi' : pairR.mapOp LePair.hi = hiR := pairR_hi

def fwdS' : SilentExitSource Reg Reg QR fwdR regs (N 10) (fun _ => 0) (fun _ => false) := fwdS
theorem fwd_typed' : argsTypedD fwdR exits regs ptys exitD (fun _ => none) = true := fwd_typed
theorem fwdR_accepted' :
    (compile fwdR exits (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true :=
  fwdR_accepted

/-- **Equal actual observations.** -/
theorem choiceObs_fwd_lo' (ch : Choice Unit QR) (store store' : Reg → Value (ULift.{1} (RAtom Unit QR)))
    (hp : store (N 10) = store' (N 10)) (ha : store (N 7) = store' (N 7)) (D : Ty Unit) :
    choiceObs (false : Bool) ch fwdR exits store D = choiceObs (false : Bool) ch loR exits store' D :=
  choiceObs_fwd_lo ch store store' hp ha D

/-- **`fwdR` is compiled-valid against `loR`.** -/
theorem fwd_lo_valid'
    {gP : LambdaSSA.FiniteCFG QR (CFG.Cyclic.Versioning.compile fwdR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {gL : LambdaSSA.FiniteCFG QR (CFG.Cyclic.Versioning.compile loR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accP : compile fwdR exits (fun i => (ins.map Prod.fst)[i]) = some gP)
    (accL : compile loR exits (fun i => (ins.map Prod.fst)[i]) = some gL) :
    RepairedRegionValidity (false : Bool) (fwdS'.compiled_hasType' (ptys := ptys) rfl fwd_typed' accP)
      (loS'.compiled_hasType' (ptys := ptys) rfl lo_typed' accL) :=
  fwd_lo_valid accP accL

/-- **`fwdR ⊑ hiR` in ordered compiled validity.** -/
theorem fwd_hi_ordered'
    {gP : LambdaSSA.FiniteCFG QR (CFG.Cyclic.Versioning.compile fwdR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {gL : LambdaSSA.FiniteCFG QR (CFG.Cyclic.Versioning.compile loR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {gQ : LambdaSSA.FiniteCFG QR (CFG.Cyclic.Versioning.compile hiR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accP : compile fwdR exits (fun i => (ins.map Prod.fst)[i]) = some gP)
    (accL : compile loR exits (fun i => (ins.map Prod.fst)[i]) = some gL)
    (accQ : compile hiR exits (fun i => (ins.map Prod.fst)[i]) = some gQ) :
    OrderedRegionValidity (false : Bool) (labelRel le)
      (fwdS'.compiled_hasType' (ptys := ptys) rfl fwd_typed' accP)
      (hiS'.compiled_hasType' (ptys := ptys) rfl hi_typed' accQ) :=
  fwd_hi_ordered accP accL accQ

/-- **The reverse is refuted categorically.** -/
theorem hi_fwd_not_ordered'
    {gP : LambdaSSA.FiniteCFG QR (CFG.Cyclic.Versioning.compile fwdR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {gQ : LambdaSSA.FiniteCFG QR (CFG.Cyclic.Versioning.compile hiR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accP : compile fwdR exits (fun i => (ins.map Prod.fst)[i]) = some gP)
    (accQ : compile hiR exits (fun i => (ins.map Prod.fst)[i]) = some gQ) :
    ¬ OrderedRegionValidity (false : Bool) (labelRel le)
      (hiS'.compiled_hasType' (ptys := ptys) rfl hi_typed' accQ)
      (fwdS'.compiled_hasType' (ptys := ptys) rfl fwd_typed' accP) :=
  hi_fwd_not_ordered accP accQ

end Silmaril.Isotope.Bridge.NamedFlat.RefineExample
