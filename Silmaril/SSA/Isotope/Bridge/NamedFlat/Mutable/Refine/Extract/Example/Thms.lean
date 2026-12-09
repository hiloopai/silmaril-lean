module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Extract.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Extract.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Example.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Extract.Example

/-! # Regression: categorical refutations in the carried-register example

#8415 proved `loR ⊑ hiR` in ordered compiled validity, and refuted the
reverse only natively and on observations. With extraction, both refutations
below are now strict **categorical** refutations of ordered compiled
validity:
- `hi_lo_not_ordered'`: the compiled `hiR` is not below the compiled
  `loR`. At `p = a = inl ()`, `hiR`'s pending `hi((inl (), inl ()))` has no
  match among `loR`'s observations (`not_hi_obs_le_lo'` of #8415), because
  `hi ≤ lo` fails.
- `op_hi_not_ordered'`: the wrong-operand `opR` is not below `hiR`,
  although its label `lo` is below `hi`. At `p = inl ()`, `a = inr ()`,
  `opR`'s pending `lo((inr (), inl ()))` has no match, because `hiR` asks
  `hi((inl (), inr ()))` on a different operand (`not_op_obs_le_hi'`).

The order is a preorder (`le_refl'`, `le_trans'`). The wrong-operand table is
in the fragment and typed (`opS'`, `op_typed'`).
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.RefineExample

open Silmaril.SSA.LambdaRTL
open ObserveExample (N)
open LetCase.Structural.Finite.Stop.PureAtom (Choice)
open Morphism.SSAIter (OrderedRegionValidity)

theorem le_refl'' : ∀ f : QR, le f f = true := le_refl'
theorem le_trans'' : ∀ f g h : QR, le f g = true → le g h = true → le f h = true := le_trans'

def opS' : SilentExitSource Reg Reg QR opR regs (N 10) (fun _ => 0) (fun _ => false) := opS
theorem op_typed' : argsTypedD opR exits regs ptys exitD (fun _ => none) = true := op_typed

/-- **The wrong operand fails the observation order.** -/
theorem not_op_obs_le_hi' (ch : Choice Unit QR) (D : Ty Unit) :
    ¬ ObsLe le (choiceObs (false : Bool) ch opR exits splitStore D)
      (choiceObs (false : Bool) ch hiR exits splitStore D) :=
  not_op_obs_le_hi ch D

/-- **`hi ≤ lo` is refuted categorically.** -/
theorem hi_lo_not_ordered'
    {gP : LambdaSSA.FiniteCFG QR (CFG.Cyclic.Versioning.compile loR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {gQ : LambdaSSA.FiniteCFG QR (CFG.Cyclic.Versioning.compile hiR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accP : compile loR exits (fun i => (ins.map Prod.fst)[i]) = some gP)
    (accQ : compile hiR exits (fun i => (ins.map Prod.fst)[i]) = some gQ) :
    ¬ OrderedRegionValidity (false : Bool) (labelRel le)
      (hiS'.compiled_hasType' (ptys := ptys) rfl hi_typed' accQ)
      (loS'.compiled_hasType' (ptys := ptys) rfl lo_typed' accP) :=
  hi_lo_not_ordered accP accQ

/-- **The wrong operand is refuted categorically.** -/
theorem op_hi_not_ordered'
    {gO : LambdaSSA.FiniteCFG QR (CFG.Cyclic.Versioning.compile opR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {gQ : LambdaSSA.FiniteCFG QR (CFG.Cyclic.Versioning.compile hiR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accO : compile opR exits (fun i => (ins.map Prod.fst)[i]) = some gO)
    (accQ : compile hiR exits (fun i => (ins.map Prod.fst)[i]) = some gQ) :
    ¬ OrderedRegionValidity (false : Bool) (labelRel le)
      (opS'.compiled_hasType' (ptys := ptys) rfl op_typed' accO)
      (hiS'.compiled_hasType' (ptys := ptys) rfl hi_typed' accQ) :=
  op_hi_not_ordered accO accQ

end Silmaril.Isotope.Bridge.NamedFlat.RefineExample
