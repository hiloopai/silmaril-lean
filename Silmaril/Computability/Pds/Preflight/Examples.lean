module

public import Silmaril.Computability.Pds.Preflight.Thms
public import Silmaril.Computability.Pds.Clause.Examples

/-!
# The preflight, run

The kernel steps the real composite machine `preflight packDown` on real `Encode.encQuery`
encodings from [the validator's examples](../Clause/Examples.lean). On a valid query the
validator's accepting count is the count to the packer's entry, and the packer then writes its
records. Invalid and malformed strings halt in `reject` at the validator's own counts, and the
packer never runs.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

@[expose] public section

namespace Silmaril.Computability.Pds.Preflight.Examples

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Clause
open Silmaril.Computability.Pds.Clause.Examples
open Silmaril.Computability.Pds.Preflight
open Silmaril.Computability.Pds.Stage

/-- What we observe after `k` preflight transitions: the label, the state, whether the input
stack holds the original bits, whether the echo, the counters and the record stacks are empty,
and the declaration records. -/
def pobs (bs : List Bool) (k : Nat) :
    Option (Option (QLbl ⊕ Pack.PLbl) × St × Bool × Bool × Bool × Bool × List Store.WSym) :=
  (runSteps (preProgram packDown) k (Turing.initList (preflight packDown) bs)).map fun c =>
    ((c.l : Option (QLbl ⊕ Pack.PLbl)), c.var, decide (c.stk (.inl .inp) = bs),
      decide (c.stk (.inl .out) = []), decide (∀ d : Ctr, c.stk (.inl (.ctr d)) = []),
      [Pack.Dst.decl, .letr, .rule, .tmp, .acc, .edge].all fun d => (c.stk (.inr d)).isEmpty,
      (c.stk (.inr Pack.Dst.decl) : List Store.WSym))

/-! ## A valid query: the handover

`q18` is valid and 22 bits long. The validator alone accepts at **760**
(`Clause.Examples`). The preflight is at the success label at 759 and at the packer's entry at
760, on the restored bits, with every other stack empty. -/

example : Raw.rawQuery (bitsOf q18) = some q18 := Raw.rawQuery_encQuery q18

example : (pobs (bitsOf q18) 759).map (fun o => (o.1, o.2.1)) =
    some (some (.inl accLabel), .start) := by decide

example : (pobs (bitsOf q18) 759).map (fun o => o.2.2) =
    some (true, true, true, true, []) := by decide

example : (pobs (bitsOf q18) 760).map (fun o => (o.1, o.2.1)) =
    some (some (.inr Pack.packEntry), .start) := by decide

example : (pobs (bitsOf q18) 760).map (fun o => o.2.2) =
    some (true, true, true, true, []) := by decide

/-- The packer's four regions cost 35 transitions here, so at `760 + 35` the composite is at
the final-states field with the declaration records `Pack.recs4` names. -/
example : Pack.packCost q18.states q18.letters + Pack.ruleCost (q18.rules.map Pack.ruleTuple)
    + Pack.edgesCost (q18.edges.map Pack.edgeTuple) = 35 := by decide

example : (pobs (bitsOf q18) 795).map (fun o => (o.1, o.2.2.2.2.2.2)) =
    some (some (.inr (.q (.lst .final .l1))),
      Pack.recs4 q18.states q18.letters q18.rules q18.edges .decl) := by decide

/-! ## Semantic rejection

`q19` decodes, but its queried state is not a control root, so `Checker.valid` fails. The
composite halts in `reject` at **851**, the validator's own count, and no records are written. -/

example : Raw.rawQuery (bitsOf q19) = some q19 := Raw.rawQuery_encQuery q19

example : Checker.valid q19 = false := by decide

example : (pobs (bitsOf q19) 851).map (fun o => (o.1, o.2.1, o.2.2.2.2.2.1)) =
    some (none, .reject, true) := by decide

example : pobs (bitsOf q19) 852 = none := by decide

/-- `q12` decodes and has no edges, but its queried state was never declared: rejected at 497,
the validator's count. -/
example : (pobs (bitsOf q12) 497).map (fun o => (o.1, o.2.1)) = some (none, .reject) := by
  decide

/-! ## Syntax rejection

A truncated string and one with a trailing bit: `rawQuery` decodes neither, and the composite
halts in `reject` at the validator's counts, 12 and 30. -/

example : Raw.rawQuery ((bitsOf q18).take 9) = none := by decide

example : (pobs ((bitsOf q18).take 9) 12).map (fun o => (o.1, o.2.1, o.2.2.2.2.2.1)) =
    some (none, .reject, true) := by decide

example : Raw.rawQuery (bitsOf q18 ++ [false]) = none := by decide

example : (pobs (bitsOf q18 ++ [false]) 30).map (fun o => (o.1, o.2.1, o.2.2.2.2.2.1)) =
    some (none, .reject, true) := by decide

end Silmaril.Computability.Pds.Preflight.Examples

end
