module

public import Silmaril.ProofFormats.TLA.Integer.Steps.Examples
public meta import Silmaril.ProofFormats.TLA.Integer.NamedHave.Edits
public meta import Silmaril.ProofFormats.TLA.Integer.Steps.Examples
import all Silmaril.Logic.Temporal.TLA.Resolution.Names

/-! # Plain `BY` without the named `HAVE` fact

This continuation neither cites `<2>h` nor activates it with `USE`. The mixed `HAVE` and named
`SUFFICES` examples reuse this countervaluation without the cited proof's certificates. -/

namespace Silmaril.ProofFormats.TLA.Integer.NamedHave.Plain.Examples

open Silmaril.Logic.Temporal.TLA
open Smt.Integer Smt.Integer.Leaf DataElab DataElab.Tagged Resolution
open Integer.Steps.Examples (quoteResolved)
open Integer.NamedHave.Examples (withExact)

universe u

/-- The typed proof of a resolution under `LeafPolicy.namedHad`, or the adapter's error. -/
@[expose] public def plainWith (r : Profile.ResolvedProof) : Except Profile.Error Steps.Proof :=
  Profile.toProofWith .namedHad r

@[expose] public def absent : Steps.Proof :=
  (plainWith (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withExact [("<2> QED BY ONLY <2>h, ", "<2> QED BY ")]))))
    |>.toOption.get (by decide +kernel)

@[expose] public def absentContinuation : Scoped := absent.scoped[1]'(by decide +kernel)

/-- `F` is in the leaf's scope but not usable: no source citation and no `USE`. -/
public theorem absent_usable : absentContinuation.only = false ∧
    absentContinuation.citations =
      [.hypothesis "Gap" "Upper", .assumption "Width", .assumption "Small"] ∧
    absentContinuation.statement.facts.any (·.origin == .namedHad 2 "h") = true ∧
    absentContinuation.usable.map (·.origin) =
      [.assumption (some "Width"), .assumption (some "Small"), .domain, .domain, .domain,
        .hypothesis (some "Upper")] := by
  decide +kernel

/-! ## A countervaluation of the absent continuation, checked in Lean

`d = 1, x = y = 0, flag = FALSE`: `d \in Int`, `d <= 1` and `Gap!Upper` (`y < x + d \/ flag`)
hold, the domains hold, and `flag` does not. `F` would exclude it (`x + 1 <= y` fails). -/

@[expose] public def absentAdmitted : Admitted :=
  absentContinuation.admit.toOption.get (by decide +kernel)

public theorem absent_admit : absentContinuation.admit = .ok absentAdmitted :=
  Integer.Steps.Examples.ok_get _

/-- The leaf declares `d`, `x` and `y` as integers and `flag` as a Boolean, in that order. -/
example : absentAdmitted.problem.context.map (·.2) = [.int, .int, .int, .bool] := by
  decide +kernel

/-- `d`, the first declared constant, is `1`; `x` and `y` are `0`. -/
@[expose] public def counterInts (id : BindingId) : Int :=
  if some id = absentAdmitted.problem.context.head?.map (·.1) then 1 else 0

/-- `flag` is `FALSE`. -/
@[expose] public def counterBools (_ : BindingId) : Bool := false

public theorem counter_sorted : ∀ q ∈ absentAdmitted.problem.context,
    q.2 = .bool → (q.1, Kind.int) ∉ absentAdmitted.problem.context := by
  decide +kernel

public theorem counter_sat : (absentAdmitted.problem.assertions.all fun φ =>
    (assignmentModel absentAdmitted.problem.context counterInts counterBools).eval φ) = true := by
  decide +kernel

/-- The check is not vacuous: with `d = 0` as well, `Gap!Upper` fails. -/
example : (absentAdmitted.problem.assertions.all fun φ =>
    (assignmentModel absentAdmitted.problem.context (fun _ => 0) counterBools).eval φ) =
      false := by
  decide +kernel

/-- Without `F` the continuation is invalid in every policy: reading plain `BY` never adds the
hidden `F`. -/
public theorem absent_invalid (policy : Policy.{u}) : ¬ absentContinuation.Valid policy :=
  Scoped.not_valid_of_assignment absent_admit counter_sorted
    fun φ member => List.all_eq_true.mp counter_sat φ member

end Silmaril.ProofFormats.TLA.Integer.NamedHave.Plain.Examples
