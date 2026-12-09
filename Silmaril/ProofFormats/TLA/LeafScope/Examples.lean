module

public import Silmaril.Logic.Temporal.TLA.Smt.Integer.Leaf.Thms
public import Silmaril.Logic.Temporal.TLA.LeafScope.Thms
public import Silmaril.ProofFormats.TLA.Integer.Leaf.Examples
import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.Thms
import Silmaril.Logic.SAT.LRAT.Thms
import all Silmaril.Logic.Temporal.TLA.Resolution.Names
public meta import Silmaril.ProofFormats.TLA.Integer.Leaf.Examples
meta import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.Defs
meta import Silmaril.Logic.Temporal.TLA.Smt.Integer.Source.Leaf.Defs

/-! # One `BY ONLY` leaf, scoped once, read by two clients

The module `SharedScope` is in both profiles: it has no `EXTENDS` and no theorem-level `NEW`
(which `ProofFrontEnd` does not read), and only Boolean constants (which the typed integer
encoder sorts). Its leaf `BY ONLY Keep!Held, Kind` is scoped by the shared `LeafScope` rules
in both clients:

* `ProofFrontEnd.prepare` lists the usable facts `Keep!Held` and the assumption `Kind`
  (source unit 1), in citation order;
* `Smt.Integer.Source.Leaf.leaf` keeps `Kind` and `Held`, in source order, and drops the
  uncited `Spare`, the uncited `Noise` and the unlabelled `q => p`, as `ProofFrontEnd` does;
* both refuse a misspelt label, another theorem's label, an unknown name and a positional
  selector.

The integer path then certifies the leaf from exactly those facts (`leaf_valid`, `keep`): the
constant `p` is sorted by the cited `Kind`. With `BY ONLY Keep!Held` alone, the exact checker
of `ProofFrontEnd` still certifies the leaf (the hypothesis is the goal), and the integer
path refuses it: `p` has no sort in the scoped context, and `Kind`, although in the module,
is not borrowed.

The clients differ where their profiles do, not in scoping. A plain `BY` is read by
`ProofFrontEnd` (citations plus `USE`d facts; as before, module assumptions are not implicitly
usable, unlike tlapm), while the integer front end leaves it unresolved, since it reads no
`USE` scope.
-/

namespace Silmaril.ProofFormats.TLA.LeafScope.Examples

open Silmaril.Logic.Temporal.TLA
open Smt.Integer Smt.Integer.Leaf DataElab DataElab.Tagged Resolution
open LeafScope (Origin Citation)
open Silmaril.Logic.SAT (LRAT.Step LRAT.check)

universe u

/-- `SharedScope` with the given proof of `Keep`. -/
@[expose] public def withProof (proof : String) : String :=
  "---- MODULE SharedScope ----
CONSTANT p, q
ASSUME Kind == p \\in BOOLEAN
ASSUME Spare == q \\in BOOLEAN
THEOREM Keep == ASSUME Held :: p, Noise :: q, q => p PROVE p
" ++ proof ++ "
===="

@[expose] public def source : String := withProof "BY ONLY Keep!Held, Kind"

/-! ## `ProofFrontEnd` -/

/-- The usable facts of each theorem's leaf, and whether the exact checker certifies it. -/
def frontEnd (text : String) : Except ProofFrontEnd.Diagnostic
    (List (List ProofFrontEnd.FactRef) × List Bool) := do
  let context ← ProofFrontEnd.prepare text
  return (context.theorems.map (·.usable.facts), context.checkExact.map (·.2.isSome))

#guard match frontEnd source with
  | .ok (facts, exact) => facts == [[.hypothesis "Held", .assumption 1]] && exact == [false]
  | .error _ => false

#guard match frontEnd (withProof "BY ONLY Keep!Held") with
  | .ok (facts, exact) => facts == [[.hypothesis "Held"]] && exact == [true]
  | .error _ => false

/-! ## The typed integer leaf -/

/-- The usable origins of the integer leaf, or its refusal. -/
def integer (text : String) : Except String (List Origin × Bool) := do
  let leaf ← (Smt.Integer.Source.Leaf.leaf text "Keep").mapError reprStr
  return (leaf.usable.map (·.origin), leaf.admit.isOk)

#guard integer source ==
  .ok ([.assumption (some "Kind"), .hypothesis (some "Held")], true)

-- Without `Kind`, `p` has no sort in the scoped context: refused, not certified.
#guard integer (withProof "BY ONLY Keep!Held") == .ok ([.hypothesis (some "Held")], false)

/-! ## The same refusals -/

/-- `ProofFrontEnd` refuses the proof, and the integer leaf refuses the citation or the
proof. -/
def bothRefuse (proof : String) : Bool :=
  let text := withProof proof
  (match frontEnd text with | .error _ => true | .ok _ => false) &&
  (match Smt.Integer.Source.Leaf.leaf text "Keep" with
    | .error _ => true
    | .ok leaf => !leaf.admit.isOk && !leaf.check.isOk)

#guard bothRefuse "BY ONLY Keep!Hld, Kind"
#guard bothRefuse "BY ONLY Other!Held, Kind"
#guard bothRefuse "BY ONLY Keep!Held, Kid"
#guard bothRefuse "BY ONLY Keep!1, Kind"

-- Plain `BY`: a profile difference, not a scoping one.
#guard (frontEnd (withProof "BY Keep!Held, Kind")).isOk &&
  !(Smt.Integer.Source.Leaf.leaf (withProof "BY Keep!Held, Kind") "Keep").isOk

/-! ## The certified leaf -/

set_option maxRecDepth 8192

@[expose] public def leaf : ByOnly := by_elab Integer.Leaf.Examples.quoteLeaf source "Keep"

example : leaf.usable.map (·.origin) = [.assumption (some "Kind"), .hypothesis (some "Held")] :=
  by decide +kernel

@[expose] public def admitted : Admitted := leaf.admit.toOption.get (by decide +kernel)

theorem ok_get {ε α : Type} {e : Except ε α} (h : e.toOption.isSome) :
    e = .ok (e.toOption.get h) := by
  cases e with
  | ok => rfl
  | error => simp [Except.toOption] at h

public theorem admit_eq : leaf.admit = .ok admitted := ok_get _

/-- `p` is Boolean, sorted by the cited `Kind`. -/
example : admitted.problem.context.map (·.2) = [.bool] := by decide +kernel

/-- No integer lemma is needed: `p` and the negated goal `¬p`. -/
@[expose] public def certificate : Certificate leaf := .ofAdmit admit_eq []

public theorem cnf_eq : certificate.input.cnf = [[1], [-1]] := by decide +kernel

@[expose] public def refutation : List LRAT.Step := [.add 3 [] [1, 2]]

public theorem refutation_checks : LRAT.check certificate.input.cnf refutation = true := by
  decide +kernel

/-- The leaf judgment: the usable facts entail the goal, in every policy. -/
public theorem leaf_valid (policy : Policy.{u}) : leaf.Valid policy :=
  certificate.valid_of_lrat (fun _ h => nomatch h) refutation refutation_checks policy

/-- The parsed theorem, from its certified leaf. -/
public theorem keep (policy : Policy.{u}) : leaf.statement.obligation.Valid policy :=
  ByOnly.valid_statement (leaf_valid policy)

end Silmaril.ProofFormats.TLA.LeafScope.Examples
