module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.SilentExit.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Example

/-! # Regression: ordered request labels with carried state

**Native judgment.**
- `lo_refines_hi'`: `loR ⊑ hiR`. The refined request `lo((p, a))` writes its
  reply into `a`, which the next request `q((p, a))` reads.
- `not_hi_refines_lo'`: the reverse is rejected.
- `op_not_refines_hi'`: `opR`, with the changed operand `lo((a, p))`, is
  rejected.

**Actual observations.**
- `lo_obs_le_hi'`: the one-way order `ObsLe le` holds for every choice,
  store and packed exit type.
- `not_hi_obs_le_lo'`: the reverse order fails. From `p = a = inl ()`,
  `hiR` can stop pending on `hi((inl (), inl ()))`. Every pending stop of
  `loR` at that point is on `lo`, and `hi ≤ lo` fails.

**Ordered compiled categorical validity.** `lo_hi_ordered'` gives
`OrderedRegionValidity false (labelRel le)` at the derived region typings of
the accepted compilations (`loS'`, `hiS'`, `lo_typed'`, `hi_typed'`). The
reverse categorical inequality is refuted in `Refine/Extract/Example`, by
extraction through an ordered separating model.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.RefineExample

open Silmaril.SSA.LambdaRTL
open ObserveExample (N)
open LetCase.Structural.Finite.Stop.PureAtom (Choice)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom)
open Morphism.SSAIter (OrderedRegionValidity)

theorem lo_refines_hi' : RTLRefines le loR hiR = true := lo_refines_hi
theorem not_hi_refines_lo' : RTLRefines le hiR loR = false := not_hi_refines_lo
theorem op_not_refines_hi' : RTLRefines le opR hiR = false := op_not_refines_hi
theorem le_sig' : LabelSig (α := Unit) le := le_sig
theorem qr_visible' : ∀ f : QR, ¬ IsPure false f := qr_visible
theorem lo_oneRequest' : loR.oneRequestBlocks = true := lo_oneRequest

/-- **Actual observations are ordered.** -/
theorem lo_obs_le_hi' (ch : Choice Unit QR) (store : Reg → Value (ULift.{1} (RAtom Unit QR))) (D : Ty Unit) :
    ObsLe le (choiceObs (false : Bool) ch loR exits store D) (choiceObs (false : Bool) ch hiR exits store D) :=
  lo_obs_le_hi ch store D

/-- **The reverse order fails on actual observations.** -/
theorem not_hi_obs_le_lo' (ch : Choice Unit QR) (D : Ty Unit) :
    ¬ ObsLe le (choiceObs (false : Bool) ch hiR exits (fun _ => .inl .unit) D)
      (choiceObs (false : Bool) ch loR exits (fun _ => .inl .unit) D) :=
  not_hi_obs_le_lo ch D

def loS' : SilentExitSource Reg Reg QR loR regs (N 10) (fun _ => 0) (fun _ => false) := loS
def hiS' : SilentExitSource Reg Reg QR hiR regs (N 10) (fun _ => 0) (fun _ => false) := hiS

theorem lo_typed' : argsTypedD loR exits regs ptys exitD (fun _ => none) = true := lo_typed
theorem hi_typed' : argsTypedD hiR exits regs ptys exitD (fun _ => none) = true := hi_typed
theorem loR_accepted' :
    (compile loR exits (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true :=
  loR_accepted
theorem hiR_accepted' :
    (compile hiR exits (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true :=
  hiR_accepted

/-- **Ordered compiled categorical validity of `loR ⊑ hiR`.** -/
theorem lo_hi_ordered'
    {gP : LambdaSSA.FiniteCFG QR (CFG.Cyclic.Versioning.compile loR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {gQ : LambdaSSA.FiniteCFG QR (CFG.Cyclic.Versioning.compile hiR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accP : compile loR exits (fun i => (ins.map Prod.fst)[i]) = some gP)
    (accQ : compile hiR exits (fun i => (ins.map Prod.fst)[i]) = some gQ) :
    OrderedRegionValidity (false : Bool) (labelRel le)
      (loS'.compiled_hasType' (ptys := ptys) rfl lo_typed' accP)
      (hiS'.compiled_hasType' (ptys := ptys) rfl hi_typed' accQ) :=
  lo_hi_ordered accP accQ

end Silmaril.Isotope.Bridge.NamedFlat.RefineExample
