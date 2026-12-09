module

public import Silmaril.ProofFormats.TLA.Alethe.Examples
public import Silmaril.Logic.Consequence.Resolution.Erasure.Thms
public import Silmaril.Logic.ATP.LRAT.Thms
import Silmaril.Logic.Reduction.Thms
import Silmaril.Logic.SAT.LRAT.Thms
import all Silmaril.ProofFormats.TLA.Alethe.Examples
import all Silmaril.Logic.Consequence.Resolution.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Defs
import all Silmaril.Logic.Temporal.TLA.ProofFrontEnd.Defs
import all Silmaril.Logic.Temporal.TLA.Resolution.Names
import all Silmaril.Logic.Temporal.TLA.Smt.Defs
import all Init.Data.Repr
import Lean
meta import Silmaril.Logic.Temporal.TLA.Smt.Defs
meta import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.Defs
meta import Silmaril.Logic.Consequence.Resolution.Erasure.Defs
meta import Silmaril.Logic.SAT.LRAT.Defs
meta import Lean

/-! # A parsed TLA+ obligation closed by an LRAT refutation of its theory erasure

The parsed `Disjunction.FromEither` obligation is encoded by `TLA.Smt.reduction` into SMT
assertions over the equality atoms `p0`, `p1`, `p2`. `Resolution.Erasure.reduction` erases those
atoms to DIMACS variables and emits a Tseitin CNF. A pinned CaDiCaL 2.1.3 run supplied an LRAT
refutation of exactly that CNF. The kernel checks the refutation with the existing LRAT checker
against the CNF it computes from the obligation, and the composed `SoundReduction` transports it
back to `Obligation.Valid`. The solver's verdict is not used.

Controls cover repeated atoms, consistent renaming, altered CNFs and certificates, and an
obligation whose erased CNF is satisfiable although the obligation is valid.
-/

namespace Silmaril.ProofFormats.TLA.Erasure.Examples

open Silmaril.Logic.Temporal.TLA
open DataElab ProofFrontEnd
open Silmaril.Logic.Smt (SE)
open Silmaril.Logic.SAT (CNF)
open Silmaril.Logic.SAT.LRAT (Step check)
open Silmaril.Consequence.Resolution (Holds)
open Silmaril.Consequence.Resolution.Erasure (cnf atoms var table)
open Silmaril.ProofFormats.TLA.Alethe.Examples (obligation source)

universe u

/-- DIMACS written for the solver from `Dimacs.write` of the emitted CNF. -/
public def dimacsFixture : String :=
  include_str "../../../../tests/erasure/cadical-2.1.3/tla-disjunction.cnf"

/-- The LRAT output of the pinned CaDiCaL run on `dimacsFixture`. -/
public def lratFixture : String :=
  include_str "../../../../tests/erasure/cadical-2.1.3/tla-disjunction.lrat"

meta section

open Lean

deriving instance ToExpr for Step

private meta def ints (line : String) : Except String (List Int) :=
  (line.splitOn " ").filter (· ≠ "") |>.mapM fun word =>
    match word.toInt? with
    | some n => .ok n
    | none => .error s!"not an integer: {word}"

/-- Split a list of integers at its first zero. -/
private meta def untilZero : List Int → Except String (List Int × List Int)
  | [] => .error "missing 0"
  | 0 :: rest => .ok ([], rest)
  | x :: rest => do
    let (xs, rest) ← untilZero rest
    return (x :: xs, rest)

/-- Read textual LRAT addition and deletion lines. RAT hints are refused. -/
meta def readLrat (text : String) : Except String (List Step) :=
  ((text.splitOn "\n").filter (fun l => l.toList.any fun c => !c.isWhitespace)).mapM fun line => do
    match (line.splitOn " ").filter (· ≠ "") with
    | id :: "d" :: rest =>
      let some _ := id.toNat? | throw s!"bad id: {line}"
      let (ids, tail) ← untilZero (← ints (" ".intercalate rest))
      unless tail.isEmpty && ids.all (0 < ·) do throw s!"bad deletion: {line}"
      return .del (ids.map Int.toNat)
    | id :: rest =>
      let some id := id.toNat? | throw s!"bad id: {line}"
      let (lits, rest) ← untilZero (← ints (" ".intercalate rest))
      let (hints, tail) ← untilZero rest
      unless tail.isEmpty do throw s!"trailing input: {line}"
      unless hints.all (0 < ·) do throw s!"RAT hints are not read: {line}"
      return .add id lits (hints.map Int.toNat)
    | [] => throw "empty line"

/-- Read a DIMACS file to the signed integer stream of `Dimacs.write`, checking its header. -/
meta def readDimacs (text : String) : Except String (List Int) := do
  let lines := (text.splitOn "\n").filter fun l => (l.toList.any fun c => !c.isWhitespace) && !l.startsWith "c"
  let header :: body := lines | throw "empty DIMACS"
  let ["p", "cnf", vars, count] := (header.splitOn " ").filter (· ≠ "") | throw "bad header"
  let xs ← ints (" ".intercalate body)
  unless vars.toNat? = some (xs.foldl (fun m x => max m x.natAbs) 0) do throw "variable count"
  unless count.toNat? = some (xs.count 0) do throw "clause count"
  return xs

private meta def quoteSteps (text : String) : Elab.Term.TermElabM Lean.Expr := do
  return toExpr (← ofExcept (readLrat text))

private meta def quoteInts (text : String) : Elab.Term.TermElabM Lean.Expr := do
  return toExpr (← ofExcept (readDimacs text))

/-- The emitted CNF for a TLA+ module with one theorem, run through the same pipeline. -/
meta def cnfOf (text : String) : Except String CNF := do
  let context ← (prepare text).mapError reprStr
  let [input] := context.theorems | throw "expected one theorem"
  let admitted ← (Smt.admit input).mapError reprStr
  return cnf admitted.problem.assertions

end

set_option maxRecDepth 8192

private def input : Smt.Admitted := (Smt.admit obligation).toOption.get (by decide +kernel)

/-- The SMT assertions emitted for the parsed obligation, as sent to the Alethe path. -/
public def assertions : List SE := input.problem.assertions

/-- The exact CNF emitted by theory erasure. -/
public def formula : CNF := cnf assertions

/-- The solver's LRAT lines, read during elaboration; only the kernel check below trusts them. -/
public def refutation : List Step := by_elab quoteSteps lratFixture

private def fixtureStream : List Int := by_elab quoteInts dimacsFixture

/-- The solver input is the DIMACS image of the emitted CNF, and it reads back unchanged. -/
example : Silmaril.Logic.SAT.Dimacs.write formula = fixtureStream := by decide +kernel

example : Silmaril.Logic.SAT.Dimacs.cnf fixtureStream = formula := by
  rw [← (show Silmaril.Logic.SAT.Dimacs.write formula = fixtureStream by decide +kernel)]
  exact Silmaril.Consequence.Resolution.Erasure.dimacs_roundtrip _

/-- The refutation is accepted on exactly the emitted CNF. -/
public theorem refutation_checks : check formula refutation = true := by decide +kernel

/-- The parsed obligation holds in every TLA+ interpretation: the SMT encoding and the theory
erasure are composed with the generic reduction API and closed by the checked LRAT proof. -/
public theorem fromEither {V : Type u} (model : Interpretation V) : obligation.Valid model := by
  apply ((Smt.reduction model).comp Silmaril.Consequence.Resolution.Erasure.reduction).certifyChecked
    (p := input) Silmaril.Logic.ATP.LRAT.checker
  rintro F ⟨q, hq, hF⟩
  change q ∈ [input.problem.assertions] at hq
  obtain rfl := List.mem_singleton.1 hq
  obtain rfl : F = formula := hF
  exact ⟨refutation, refutation_checks⟩

/-! ## Repeated atoms and renaming -/

-- `C = 0` occurs in three assertions (twice under `\/`, once negated in the goal). Each of the
-- three theory atoms gets one variable, shared by every occurrence.
example : atoms assertions = [.atom "p0", .atom "p1", .atom "p2"] ∧
    (atoms assertions).map (var assertions) = [1, 2, 5] := by decide +kernel

/-- Renaming the atoms apart at one occurrence of `p2` breaks the shared variable. The
resulting abstraction is satisfiable, so no certificate can refute it. -/
private def split : List SE :=
  assertions.set 2 (.list [.atom "or", .list [.atom "not", .atom "p1"], .atom "p2'"])

example : (cnf split).eval (fun v => [2, 3, 4, 6, 8, 9, 10].contains v) = true := by
  decide +kernel

example : check (cnf split) refutation = false := by decide +kernel

mutual
/-- A consistent renaming of display names leaves the emitted CNF unchanged: numbering follows
the first occurrence of each structural atom, not its spelling. -/
private def rename : SE → SE
  | .atom "p0" => .atom "x"
  | .atom "p1" => .atom "y"
  | .atom "p2" => .atom "z"
  | .atom s => .atom s
  | .list xs => .list (renameList xs)
private def renameList : List SE → List SE
  | [] => []
  | x :: xs => rename x :: renameList xs
end

example : cnf (assertions.map rename) = formula := by decide +kernel

-- Renaming the TLA+ constants reaches the same emitted CNF from the parsed source.
#guard cnfOf (source.replace "CONSTANT A, B, C" "CONSTANT Xa, Xb, Xc"
  |>.replace "(A = 0)" "(Xa = 0)" |>.replace "(A /= 0)" "(Xa /= 0)"
  |>.replace "(B = 0)" "(Xb = 0)" |>.replace "(B /= 0)" "(Xb /= 0)"
  |>.replace "(C = 0)" "(Xc = 0)" |>.replace "PROVE C = 0" "PROVE Xc = 0") == .ok formula

/-! ## Altered CNFs and certificates -/

-- Dropping the unit clause for the negated goal.
example : check formula.dropLast refutation = false := by decide +kernel

-- The obligation without its local hypothesis emits a CNF the certificate does not refute.
#guard match cnfOf (source.replace r#"ASSUME (B /= 0) \/ (C = 0) PROVE "# "") with
  | .ok F => F ≠ formula && !check F refutation
  | .error _ => false

-- A changed hint, a missing final step, and an empty certificate (a bare verdict).
example : check formula (refutation.map fun
    | .add 25 lits _ => .add 25 lits [23, 24, 1]
    | s => s) = false := by decide +kernel
example : check formula refutation.dropLast = false := by decide +kernel
example : check formula [] = false := by decide +kernel

-- The certificate reader refuses RAT hints and malformed lines.
#guard (readLrat "25 0 23 -24 16 1 0").isOk = false
#guard (readLrat "25 0 23 24").isOk = false
#guard (readDimacs (dimacsFixture.replace "p cnf 9 19" "p cnf 9 18")).isOk = false

/-! ## A satisfiable abstraction is not a theory model

`Transitivity.Chain` proves `a = c` from `a = b` and `b = c`; the existing typed Alethe path
checks it (`RigidEquality.chain`). Its Boolean abstraction has independent atoms for the three
equalities, and the assignment making `a = b` and `b = c` true and `a = c` false satisfies the
erased CNF. No interpretation realizes that assignment, so satisfiability of the erased CNF
says nothing about a theory countermodel, and no LRAT certificate can close this obligation
through theory erasure. -/

private def transitivityInput : Smt.Admitted :=
  (Smt.admit Alethe.Examples.RigidEquality.transitivityObligation).toOption.get (by decide +kernel)

private def transitivityFormula : CNF := cnf transitivityInput.problem.assertions

example : transitivityFormula.eval (fun v => v == 1 || v == 2 || v == 4) = true := by
  decide +kernel

theorem transitivity_abstraction_sat : ¬ transitivityFormula.Unsat := fun h => by
  have := h (fun v => v == 1 || v == 2 || v == 4)
  revert this
  decide +kernel

theorem transitivity_no_certificate (proof : List Step) : check transitivityFormula proof = false :=
  Bool.eq_false_iff.2 fun h => transitivity_abstraction_sat (Silmaril.Logic.SAT.LRAT.check_sound h)

example {V : Type} (model : Interpretation V) :
    Alethe.Examples.RigidEquality.transitivityObligation.Valid model :=
  Alethe.Examples.RigidEquality.chain model

open Lean in
run_cmd do
  for theoremName in [``Silmaril.Consequence.Resolution.Erasure.reduction,
      ``Silmaril.Consequence.Resolution.Erasure.unsat_of_cnf_unsat,
      ``Silmaril.Consequence.Resolution.Erasure.eval_assignment,
      ``Silmaril.Consequence.Resolution.Erasure.assignment_atom,
      ``Silmaril.Consequence.Resolution.Erasure.coherent,
      ``Silmaril.Consequence.Resolution.Erasure.dimacs_roundtrip,
      ``refutation_checks, ``fromEither, ``transitivity_no_certificate] do
    let axioms ← collectAxioms theoremName
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected theory-erasure axioms for {theoremName}: {axioms}"

end Silmaril.ProofFormats.TLA.Erasure.Examples
