module

public import Silmaril.Logic.Temporal.TLA.Smt.Thms
import Silmaril.ProofFormats.Alethe.Thms
public import Silmaril.Logic.Temporal.TLA.Smt.RigidEquality.Thms
import Silmaril.ProofFormats.Alethe.RigidEquality.Defs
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
meta import Silmaril.Logic.Temporal.TLA.Smt.RigidEquality.Defs
meta import Silmaril.ProofFormats.Alethe.Defs
meta import Silmaril.ProofFormats.Alethe.RigidEquality.Defs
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

/-- Output of the pinned cvc5 run described in `docs/projects/logic/tla-alethe.md`. -/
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
  let .leaf .missing _ _ := input.proof | throwError "expected a theorem with no source proof"
  let locals ← input.hypotheses.mapM fun hyp => do
    return mkApp2 (mkConst ``LocalHypothesis.mk) (toExpr hyp.label) (← quoteProposition hyp.proposition)
  let globals ← input.moduleAssumptions.mapM fun assumption => do
    return mkApp3 (mkConst ``Assumption.mk) (toExpr assumption.unit) (toExpr assumption.name)
      (← quoteProposition assumption.proposition)
  let statement := mkAppN (mkConst ``TheoremStatement.mk) #[toExpr input.unit, toExpr input.name,
    ← Meta.mkListLit (mkConst ``LocalHypothesis) locals, ← quoteProposition input.goal,
    mkApp3 (mkConst ``FormulaProof.leaf) (mkConst ``Unresolved.missing) (mkConst ``Usable.empty)
      (mkConst ``LeafViews.empty)]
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

open Silmaril.Logic.Smt (readForms)
open Silmaril.Consequence.Resolution.RigidEquality renaming Rule → RigidRule

private def source : String := r#"---- MODULE Symmetry ----
CONSTANT a, b
THEOREM Swap == ASSUME a = b PROVE b = a
====
"#

private def contextSource : String := r#"---- MODULE Context ----
CONSTANT a, b, c, d, e, f
ASSUME Either == (a = b) \/ (c = d)
ASSUME FromA == ~(a = b) \/ (e = f)
THEOREM FromEither == ASSUME (c /= d) \/ (e = f), TRUE /\ ~FALSE PROVE e = f
====
"#

private def transitivitySource : String := r#"---- MODULE Transitivity ----
CONSTANT a, b, c
ASSUME First == a = b
THEOREM Chain == ASSUME b = c PROVE a = c
====
"#

public def obligation : Obligation := by_elab quoteObligation source

public def contextObligation : Obligation := by_elab quoteObligation contextSource

public def transitivityObligation : Obligation := by_elab quoteObligation transitivitySource

private def input : Smt.RigidEquality.Admitted :=
  (Smt.RigidEquality.admit obligation).toOption.get (by decide +kernel)

private def contextInput : Smt.RigidEquality.Admitted :=
  (Smt.RigidEquality.admit contextObligation).toOption.get (by decide +kernel)

private def transitivityInput : Smt.RigidEquality.Admitted :=
  (Smt.RigidEquality.admit transitivityObligation).toOption.get (by decide +kernel)

public def problem : Smt.RigidEquality.Problem := input.problem

public def contextProblem : Smt.RigidEquality.Problem := contextInput.problem

public def transitivityProblem : Smt.RigidEquality.Problem := transitivityInput.problem

private def swapTrace : String := include_str "../../../../tests/alethe/cvc5-1.4.2/tla-symmetry.alethe"

private def contextTrace : String := include_str "../../../../tests/alethe/cvc5-1.4.2/tla-context.alethe"

private def transitivityTrace : String :=
  include_str "../../../../tests/alethe/cvc5-1.4.2/tla-transitivity.alethe"

meta section

open Lean

deriving instance ToExpr for RigidRule

private meta def quoteRigidLines (assertions : List SE) (trace : String) :
    Elab.Term.TermElabM Lean.Expr := do
  let lines ← ofExcept ((Alethe.RigidEquality.readProof assertions trace.toUTF8.toList).mapError reprStr)
  return toExpr lines


end

private def lines : List (Line RigidRule Clause) := by_elab quoteRigidLines problem.assertions swapTrace

private def contextLines : List (Line RigidRule Clause) :=
  by_elab quoteRigidLines contextProblem.assertions contextTrace

-- The unchanged pinned trace: equiv_pos2, trans, refl, cong, rare_rewrite "eq-refl",
-- evaluate and resolution, all checked.
private def transitivityLines : List (Line RigidRule Clause) :=
  by_elab quoteRigidLines transitivityProblem.assertions transitivityTrace

private theorem certify {V : Type} (model : Interpretation V) (admitted : Smt.RigidEquality.Admitted)
    (proof : List (Line RigidRule Clause))
    (checked : Smt.RigidEquality.checker.check admitted.problem proof = true) :
    admitted.obligation.Valid model := by
  apply (Smt.RigidEquality.reduction model).certifyChecked (p := admitted) Smt.RigidEquality.checker
  intro q hq
  obtain rfl : q = admitted.problem := Set.mem_singleton_iff.mp hq
  exact ⟨proof, checked⟩

/-- The parsed symmetry theorem with the generated symbols and the pinned cvc5 replay. -/
public theorem swap {V : Type} (model : Interpretation V) : obligation.Valid model :=
  certify model input lines (by rfl)

/-- The parsed theorem with two module assumptions and two local hypotheses. -/
public theorem fromEither {V : Type} (model : Interpretation V) : contextObligation.Valid model :=
  certify model contextInput contextLines (by rfl)

/-- The parsed transitivity theorem with its module assumption and local hypothesis. -/
public theorem chain {V : Type} (model : Interpretation V) : transitivityObligation.Valid model :=
  certify model transitivityInput transitivityLines (by rfl)

example : obligation.name = some "Swap" ∧ obligation.assumptions.length = 0 ∧
    obligation.hypotheses.length = 1 := by decide +kernel

example : contextObligation.assumptions.map (·.name) = [some "Either", some "FromA"] ∧
    contextObligation.hypotheses.length = 2 := by decide +kernel

example : transitivityObligation.name = some "Chain" ∧
    transitivityObligation.assumptions.map (·.name) = [some "First"] ∧
    transitivityObligation.hypotheses.length = 1 := by decide +kernel

private def matchesFixture (p : Smt.RigidEquality.Problem) (smt : String) : Bool :=
  match readForms p.smtlib, readForms smt.toUTF8.toList with
  | some emitted, some pinned => emitted == pinned
  | _, _ => false

#guard matchesFixture problem (include_str "../../../../tests/alethe/cvc5-1.4.2/tla-symmetry.smt2")
#guard matchesFixture contextProblem (include_str "../../../../tests/alethe/cvc5-1.4.2/tla-context.smt2")
#guard matchesFixture transitivityProblem
  (include_str "../../../../tests/alethe/cvc5-1.4.2/tla-transitivity.smt2")

private meta def replaySource (source trace : String) : Except String Unit := do
  let obligation ← parseObligation source
  let p ← (Smt.RigidEquality.encode obligation).mapError reprStr
  (Alethe.RigidEquality.checkAssertions p.declarations p.assertions trace.toUTF8.toList).mapError reprStr

#guard (replaySource source swapTrace).isOk
#guard (replaySource contextSource contextTrace).isOk

private def transitivityRules : List RigidRule := transitivityLines.filterMap fun
  | .infer r _ _ => some r
  | .assume _ => none

example : transitivityLines.length = 16 ∧ transitivityRules.length = 13 := by decide

-- Every step of the unchanged trace, with string literal and symbol kept apart.
#guard (replaySource transitivitySource transitivityTrace).isOk

private meta def mutateTrace (source trace old new : String) : Except String Unit :=
  replaySource source (trace.replace old new)

local macro "transitivityMutant " old:term:max new:term:max : term =>
  `(mutateTrace transitivitySource transitivityTrace $old $new)

#guard transitivityMutant ":premises (a0 a1)" ":premises (a1 a0)" = .error (reprStr Alethe.AletheError.rejected)
#guard transitivityMutant ":rule trans" ":rule trans :args (r0)" =
  .error (reprStr (Alethe.AletheError.badArgs "t1" "trans takes no arguments"))
#guard replaySource (transitivitySource.replace "ASSUME First ==" "Unused ==") transitivityTrace =
  .error (reprStr (Alethe.AletheError.notAnAssertion "a1"))
#guard replaySource (transitivitySource.replace "ASSUME b = c PROVE " "") transitivityTrace =
  .error (reprStr (Alethe.AletheError.notAnAssertion "a1"))
#guard replaySource (transitivitySource.replace "PROVE a = c" "PROVE c = a") transitivityTrace =
  .error (reprStr (Alethe.AletheError.notAnAssertion "a2"))
-- The rewrite name must be a string literal; the symbol of the same spelling is a term.
#guard transitivityMutant "(\"eq-refl\" r2)" "(eq-refl r2)" =
  .error (reprStr (Alethe.AletheError.badArgs "t5" "rare_rewrite needs a rewrite name string first"))
#guard transitivityMutant "\"eq-refl\"" "\"eq-symm\"" =
  .error (reprStr (Alethe.AletheError.unsupportedRule "t5" "rare_rewrite eq-symm"))
#guard transitivityMutant "(\"eq-refl\" r2)" "(\"eq-refl\" r1)" = .error (reprStr Alethe.AletheError.rejected)
#guard transitivityMutant "(\"eq-refl\" r2)" "(\"eq-refl\" \"r2\")" =
  .error (reprStr (Alethe.AletheError.badArgs "t5" "a string literal where a term is expected"))
#guard transitivityMutant "(\"eq-refl\" r2)" "(\"eq-refl r2)" =
  .error (reprStr (Alethe.AletheError.syntax "the proof is not S-expressions"))
#guard transitivityMutant "(step t1 (cl @p_3)" "(step t1 (cl \"@p_3\")" =
  .error (reprStr (Alethe.AletheError.syntax "t1: a string literal outside :args"))
-- Wrong conclusions, premises and pivots in the newly checked steps.
#guard transitivityMutant "(not @p_4) false) :rule equiv_pos2" "@p_4 false) :rule equiv_pos2" =
  .error (reprStr Alethe.AletheError.rejected)
#guard transitivityMutant ":rule equiv_pos2" ":rule equiv_pos1" = .error (reprStr Alethe.AletheError.rejected)
#guard transitivityMutant ":rule cong :premises (t1 t2)" ":rule cong :premises (t2 t1)" =
  .error (reprStr Alethe.AletheError.rejected)
#guard transitivityMutant ":rule cong :premises (t1 t2)" ":rule cong :premises (t1)" =
  .error (reprStr Alethe.AletheError.rejected)
#guard transitivityMutant ":rule cong :premises (t3)" ":rule cong :premises (t1)" =
  .error (reprStr Alethe.AletheError.rejected)
#guard transitivityMutant "(cl (! (= r2 r2) :named @p_6)) :rule refl" "(cl (! (= r1 r2) :named @p_6)) :rule refl" =
  .error (reprStr Alethe.AletheError.rejected)
#guard transitivityMutant "(cl (= @p_8 false)) :rule evaluate" "(cl (= @p_8 true)) :rule evaluate" =
  .error (reprStr Alethe.AletheError.rejected)
#guard transitivityMutant ":premises (t6 t7)" ":premises (t7 t6)" = .error (reprStr Alethe.AletheError.rejected)
#guard transitivityMutant ":args (@p_5 false @p_4 false)" ":args (@p_5 true @p_4 false)" =
  .error (reprStr Alethe.AletheError.rejected)
#guard transitivityMutant ":args (@p_5 false @p_4 false)" ":args (@p_4 false @p_5 false)" =
  .error (reprStr Alethe.AletheError.rejected)
#guard transitivityMutant ":premises (t0 t9 a2)" ":premises (t0 t8 a2)" = .error (reprStr Alethe.AletheError.rejected)
#guard transitivityMutant ":rule rare_rewrite" ":rule trust" =
  .error (reprStr (Alethe.AletheError.unsupportedRule "t5" "trust"))

-- Source spellings can even exchange the names used by the emitted SMT problem.
#guard (replaySource (source.replace "CONSTANT a, b" "CONSTANT r1, r0" |>.replace
  "ASSUME a = b PROVE b = a" "ASSUME r1 = r0 PROVE r0 = r1") swapTrace).isOk

-- The recorded assertion must actually occur among the preceding assumptions or local hypotheses.
#guard replaySource (contextSource.replace "ASSUME Either ==" "Ignore ==") contextTrace =
  .error (reprStr (Alethe.AletheError.notAnAssertion "a0"))
#guard replaySource (contextSource.replace r#"(c /= d) \/ (e = f), "# "") contextTrace =
  .error (reprStr (Alethe.AletheError.notAnAssertion "a2"))
#guard replaySource (contextSource.replace "c /= d" "c = d") contextTrace =
  .error (reprStr (Alethe.AletheError.notAnAssertion "a2"))

-- These two admitted obligations emit the same SMT syntax but assign its symbols to
-- different source identities. The second mapping cannot witness admission for Swap.
private def reversed : Obligation := by_elab do
  quoteObligation (source.replace "ASSUME a = b PROVE b = a" "ASSUME b = a PROVE a = b")

private def reversedInput : Smt.RigidEquality.Admitted :=
  (Smt.RigidEquality.admit reversed).toOption.get (by decide +kernel)

example : reversedInput.problem.assertions = problem.assertions := by rfl

example : Smt.RigidEquality.encode obligation ≠ .ok reversedInput.problem := by
  have distinct : problem.ids ≠ reversedInput.problem.ids := by decide +kernel
  intro encoded
  exact distinct (congrArg Smt.RigidEquality.Problem.ids (Except.ok.inj (input.encoded.symm.trans encoded)))

#guard replaySource (source.replace "a = b" "a = 0") swapTrace =
  .error (reprStr (Smt.Error.unsupportedPremise 0))
#guard replaySource (source.replace "PROVE b = a" "PROVE {b} = {a}") swapTrace =
  .error (reprStr Smt.Error.unsupportedGoal)
#guard replaySource (source.replace "PROVE b = a" "PROVE (a = b) => (b = a)") swapTrace =
  .error (reprStr Smt.Error.unsupportedGoal)

open Lean in
run_cmd do
  for theoremName in [``Smt.holds_encodeWith, ``Smt.RigidEquality.symbolIdentity_of_idx,
      ``Smt.RigidEquality.preserves_assertions, ``Smt.RigidEquality.valid_of_refutes,
      ``Smt.RigidEquality.reduction, ``Smt.RigidEquality.checker,
      ``Consequence.Resolution.RigidEquality.finish_unsat, ``swap, ``fromEither, ``chain] do
    let axioms ← collectAxioms theoremName
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected rigid TLA+ Alethe axioms for {theoremName}: {axioms}"

end RigidEquality

end Silmaril.ProofFormats.TLA.Alethe.Examples
