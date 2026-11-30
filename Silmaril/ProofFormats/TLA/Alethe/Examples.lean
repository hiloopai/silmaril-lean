module

public import Silmaril.Logic.Temporal.TLA.Smt.Thms
import Silmaril.ProofFormats.Alethe.Thms
import Silmaril.ProofFormats.Alethe.RigidEquality.Examples
import Silmaril.Logic.Smt.Euf.Thms
import all Silmaril.ProofFormats.Alethe.Defs
import all Silmaril.Logic.Consequence.Resolution.Defs
import Silmaril.Logic.Reduction.Thms
import all Silmaril.Logic.Temporal.TLA.DataElab.Defs
import all Silmaril.Logic.Temporal.TLA.ProofFrontEnd.Defs
import all Silmaril.Logic.Temporal.TLA.Resolution.Names
import all Silmaril.Logic.Temporal.TLA.Smt.Defs
import all Init.Data.Repr
import Lean
meta import Silmaril.Logic.Temporal.TLA.Smt.Defs
meta import Silmaril.ProofFormats.Alethe.Defs
meta import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.Defs
meta import Lean

/-! An actual cvc5 refutation of a parsed TLA+ obligation, with regression checks. -/

namespace Silmaril.ProofFormats.TLA.Alethe.Examples

open Silmaril.Logic.Temporal.TLA
open DataElab ProofFrontEnd Smt
open Silmaril.ProofFormats.Alethe (readProof finish finish_unsat checkAssertions)
open Silmaril.Consequence (Line)
open Silmaril.Consequence.Resolution (Rule Clause)
open Silmaril.Logic.Smt (SE)

universe u

public def source : String := r#"---- MODULE Disjunction ----
CONSTANT A, B, C

ASSUME Either == (A = 0) \/ (B = 0)
ASSUME FromA == (A /= 0) \/ (C = 0)

THEOREM FromEither == ASSUME (B /= 0) \/ (C = 0) PROVE C = 0
====
"#

/-- Output of the pinned cvc5 run described in `docs/projects/tla-alethe.md`. -/
public def certificate : String := r#"unsat
(
(assume a0 (! (or p0 p1) :named @p_1))
(assume a1 (! (or (! (not p0) :named @p_2) p2) :named @p_3))
(assume a2 (! (or (! (not p1) :named @p_4) p2) :named @p_5))
(assume a3 (! (not p2) :named @p_6))
(step t0 (cl (! (not @p_1) :named @p_7) p0 p1) :rule or_pos)
(step t1 (cl @p_2 p2) :rule or :premises (a1))
(step t2 (cl @p_2) :rule resolution :premises (t1 a3) :args (p2 true))
(step t3 (cl @p_4 p2) :rule or :premises (a2))
(step t4 (cl @p_4) :rule resolution :premises (t3 a3) :args (p2 true))
(step t5 (cl @p_7) :rule resolution :premises (t0 t2 t4) :args (p0 true p1 true))
(step t6 (cl) :rule resolution :premises (a0 t5) :args (@p_1 true))
)
"#

meta section

open Lean

deriving instance ToExpr for Resolution.Fixity
deriving instance ToExpr for Resolution.Name
deriving instance ToExpr for Resolution.Step
deriving instance ToExpr for Resolution.Site
deriving instance ToExpr for Resolution.BindingId
deriving instance ToExpr for Logic
deriving instance ToExpr for SE
deriving instance ToExpr for Rule
deriving instance ToExpr for Line

private meta def parseObligation (text : String) : Except String Obligation := do
  let context ← (prepare text).mapError reprStr
  let [input] := context.theorems | throw "expected one theorem"
  return input

-- The existing source parser uses partial definitions. As in the data-lowering
-- examples, quote the actual lowered terms and check the quotation in the kernel.
private meta def quoteTerm (t : Term noPrimitives) : Elab.Term.TermElabM Lean.Expr := do
  let node := fun ctor args => mkAppN (mkApp2 (mkConst ctor)
    (mkConst ``noPrimitives) (mkConst ``Fragment.core)) args
  match t with
  | .rigid id => return node ``Term.rigid #[toExpr id]
  | .numeral n => return node ``Term.numeral #[toExpr n]
  | .boolean b => return node ``Term.boolean #[toExpr b]
  | .eq negated l r => return node ``Term.eq #[toExpr negated, ← quoteTerm l, ← quoteTerm r]
  | .not t => return node ``Term.not #[← quoteTerm t]
  | .logic op l r => return node ``Term.logic #[toExpr op, ← quoteTerm l, ← quoteTerm r]
  | _ => throwError "unexpected lowered fixture term: {reprStr t}"

private meta def quoteProposition (p : Proposition) : Elab.Term.TermElabM Lean.Expr := do
  return mkApp4 (mkConst ``CheckedExpr.mk) (mkConst ``noPrimitives) (mkConst ``Fragment.core)
    (← quoteTerm p.term) (← Meta.mkEqRefl (toExpr true))

private meta def quoteObligation (text : String) : Elab.Term.TermElabM Lean.Expr := do
  let input ← ofExcept (parseObligation text)
  let .leaf .missing := input.proof | throwError "expected a theorem with no source proof"
  let locals ← input.hypotheses.mapM fun hyp => do
    return mkApp2 (mkConst ``LocalHypothesis.mk) (toExpr hyp.label) (← quoteProposition hyp.proposition)
  let globals ← input.moduleAssumptions.mapM fun assumption => do
    return mkApp3 (mkConst ``Assumption.mk) (toExpr assumption.unit) (toExpr assumption.name)
      (← quoteProposition assumption.proposition)
  let statement := mkAppN (mkConst ``TheoremStatement.mk) #[toExpr input.unit, toExpr input.name,
    ← Meta.mkListLit (mkConst ``LocalHypothesis) locals, ← quoteProposition input.goal,
    mkApp (mkConst ``FormulaProof.leaf) (mkConst ``Unresolved.missing)]
  return mkApp2 (mkConst ``Obligation.mk) statement (← Meta.mkListLit (mkConst ``Assumption) globals)

private meta def quoteLines (assertions : List SE) (trace : String) : Elab.Term.TermElabM Lean.Expr := do
  let lines ← ofExcept ((readProof assertions trace.toUTF8.toList).mapError reprStr)
  return toExpr lines

end

set_option maxRecDepth 4096

public def obligation : Obligation := by_elab quoteObligation source

private def input : Admitted := (admit obligation).toOption.get (by decide +kernel)

public def problem : Problem := input.problem

private def lines : List (Line Rule Clause) := by_elab quoteLines problem.assertions certificate

example : obligation.name = some "FromEither" ∧
    obligation.assumptions.map (·.name) = [some "Either", some "FromA"] ∧
    obligation.hypotheses.length = 1 := by decide +kernel

/-- The original obligation holds with both module assumptions and its local hypothesis. -/
public theorem fromEither {V : Type u} (model : Interpretation V) : obligation.Valid model := by
  apply (reduction model).certify (p := input)
    (accepts := fun q proof => finish q proof = .ok q) (fun h => finish_unsat h)
  intro q hq
  change q ∈ [problem.assertions] at hq
  obtain rfl := List.mem_singleton.1 hq
  exact ⟨lines, by rfl⟩

#guard (checkAssertions problem.assertions certificate.toUTF8.toList).isOk

-- Change an explicit resolution pivot in a real solver proof.
#guard decide (checkAssertions problem.assertions
    (certificate.replace ":args (p2 true)" ":args (p1 true)").toUTF8.toList = .error .rejected)

-- The solver's verdict alone supplies no empty-clause derivation.
#guard decide (checkAssertions problem.assertions "unsat".toUTF8.toList = .error .notRefutation)

-- The certificate names an assumption that is now absent from the obligation.
#guard
  let withoutLocal := source.replace r#"ASSUME (B /= 0) \/ (C = 0) PROVE "# ""
  match (parseObligation withoutLocal).toOption.bind (fun obligation => (admit obligation).toOption) with
  | some reduced => decide (checkAssertions reduced.problem.assertions certificate.toUTF8.toList =
      .error (.notAnAssertion "a2"))
  | none => false

-- Set enumeration lowers successfully, and is refused even inside an equality premise.
#guard match parseObligation (source.replace r#"(B /= 0) \/ (C = 0)"# "{B} = {C}") with
  | .ok input => match admit input with
    | .error (.unsupportedPremise 2) => true
    | _ => false
  | .error _ => false

open Lean in
run_cmd do
  for theoremName in [``Smt.valid_of_refutes, ``Smt.reduction, ``Alethe.finish_unsat, ``fromEither] do
    let axioms ← collectAxioms theoremName
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected TLA+ Alethe axioms for {theoremName}: {axioms}"

namespace RigidEquality

open Silmaril.Consequence.Resolution.RigidEquality (Model Holds eq checker)
open Alethe.RigidEquality.Examples (declarations assertions)
open Silmaril.Logic (SoundReduction)

private def source : String := r#"---- MODULE Symmetry ----
CONSTANT a, b
THEOREM Swap == ASSUME a = b PROVE b = a
====
"#

public def obligation : Obligation := by_elab quoteObligation source

example : obligation.name = some "Swap" ∧ obligation.assumptions.length = 0 ∧
    obligation.hypotheses.length = 1 := by decide +kernel

private def aId : Resolution.BindingId := .declared ⟨"Symmetry", [.unit 0, .member 0]⟩
private def bId : Resolution.BindingId := .declared ⟨"Symmetry", [.unit 0, .member 1]⟩

private theorem sourceEq {V : Type} (model : Interpretation V) (v : Valuation V)
    {p : Proposition} {x y : Resolution.BindingId} (shape : p.term = .eq false (.rigid x) (.rigid y)) :
    p.holds model v ↔ v.rigid x = v.rigid y := by
  unfold Proposition.holds CheckedExpr.eval
  rw [shape]
  change model.booleans.ofProp (v.rigid x = v.rigid y) = model.booleans.trueValue ↔ _
  refine ⟨fun h => (model.booleans.holds_ofProp _).mp (h ▸ model.booleans.holds_true), ?_⟩
  intro h
  simp [h]

private def assignment {V : Type} (v : Valuation V) : Model declarations where
  carriers := ⟨fun _ => V, fun _ => ⟨v.rigid aId⟩⟩
  operation symbol _ := match symbol with
    | .rigid name _ => if name = "a" then v.rigid aId else v.rigid bId

private theorem premise_eq {V : Type} (v : Valuation V) :
    Holds (assignment v) (eq "a" "b") ↔ v.rigid aId = v.rigid bId := by
  rw [Consequence.Resolution.RigidEquality.holds_eq _ (sort := "U") (by rfl) (by rfl),
    Logic.Smt.Euf.Atom.holds_iff]
  rfl

private theorem goal_eq {V : Type} (v : Valuation V) :
    Holds (assignment v) (eq "b" "a") ↔ v.rigid bId = v.rigid aId := by
  rw [Consequence.Resolution.RigidEquality.holds_eq _ (sort := "U") (by rfl) (by rfl),
    Logic.Smt.Euf.Atom.holds_iff]
  rfl

private def reduction {V : Type} (model : Interpretation V) :
    SoundReduction (fun _ : Unit => obligation.Valid model)
      (Consequence.Refutation.Unsat (Holds (decls := declarations))) :=
  SoundReduction.ofFunction (fun _ => assertions) fun _ unsat => by
    intro v _ locals
    have nonempty : obligation.hypotheses ≠ [] := by decide +kernel
    have premise := locals _ (List.head_mem nonempty)
    have xy := (sourceEq model v (x := aId) (y := bId) rfl).mp premise
    apply (sourceEq model v (x := bId) (y := aId) rfl).mpr
    by_contra goal
    apply unsat (assignment v)
    intro φ hφ
    rcases List.mem_cons.mp hφ with rfl | hφ
    · exact (premise_eq v).mpr xy
    · obtain rfl := List.mem_singleton.mp hφ
      exact fun h => goal ((goal_eq v).mp h)

/-- The parsed theorem follows via checker soundness and the source valuation bridge. -/
public theorem swap {V : Type} (model : Interpretation V) : obligation.Valid model := by
  apply (reduction model).certifyChecked (p := ()) (checker declarations)
  intro q hq
  obtain rfl : q = assertions := Set.mem_singleton_iff.mp hq
  exact ⟨Alethe.RigidEquality.Examples.lines, Alethe.RigidEquality.Examples.checked⟩

open Lean in
run_cmd do
  let axioms ← collectAxioms ``swap
  unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
    throwError "unexpected TLA+ symmetry axioms: {axioms}"

end RigidEquality

end Silmaril.ProofFormats.TLA.Alethe.Examples
