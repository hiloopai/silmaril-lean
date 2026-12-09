module

public import Silmaril.Logic.Temporal.TLA.DataElab.Sequences.SelectSeq.Thms
import all Silmaril.Logic.Temporal.TLA.DataElab.Sequences.SelectSeq.Defs
public import Lean
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs
meta import Silmaril.Logic.Temporal.TLA.DataElab.Sequences.SelectSeq.Defs
public meta import Lean

/-! Native parsed calls, resolver diagnostics and tagged denotations. -/

namespace Silmaril.Logic.Temporal.TLA.SourceAcceptance.SelectSeq

open Resolution DataElab DataElab.Sequences.SelectSeq Data.Tagged

private meta abbrev root : ModuleId := "fixture/Filter"
private meta abbrev wanted : BindingId := .declared ⟨root, [.unit 0, .member 0]⟩
private meta abbrev seq : BindingId := .declared ⟨root, [.unit 1, .member 0]⟩

meta section

open Lean
open Elab.Term (TermElabM)

private def parse (name body : String) : TermElabM Surface.Module :=
  match Surface.Parser.parseModule s!"---- MODULE {name} ----\n{body}\n====\n" with
  | .ok source => pure source
  | .error error => throwError "{name}: {reprStr error}"

private def standards : TermElabM (Surface.Module × Surface.Module) := do
  let some folder ← IO.getEnv "SILMARIL_TLA_SEQUENCE_FIXTURES"
    | throwError "stage the pinned standard modules with tla-sequence-source/check.py"
  unless (← IO.getEnv "SILMARIL_TLA_SEQUENCE_REVISION") == some Sequences.revision do
    throwError "unexpected standard module revision"
  let read (name : String) : TermElabM Surface.Module := do
    let path := System.FilePath.mk folder / (name ++ ".tla")
    match Surface.Parser.parseModule (← IO.FS.readFile path) with
    | .ok source => return source
    | .error error => throwError "{path}: {reprStr error}"
  return (← read "Naturals", ← read "Sequences")

private def checkFixture (standards : Surface.Module × Surface.Module) (body : String)
    (unit : Nat) (imports : ImportMap := [("Sequences", Sequences.sequencesId)])
    (dependencies : Registry := []) : TermElabM (Except Sequences.SelectSeq.Diagnostic CheckedCall) := do
  let source ← parse "Filter" body
  return check standards.1 standards.2 ((root, .parsed source imports) :: dependencies) root unit 32

private def accepted : String :=
  "EXTENDS Sequences\nVARIABLE Wanted\nVARIABLE s\nKeep(item) == item = Wanted\n" ++
  "Named == SelectSeq(s, Keep)\n" ++
  "Lambda == LET Target == Wanted IN SelectSeq(s, LAMBDA item : item = Target)\n" ++
  "Local == LET Target == Wanted\n             Here(item) == item = Target\n" ++
  "         IN SelectSeq(s, Here)\n" ++
  "Concrete == SelectSeq(<<1, 2, 1, 3>>, LAMBDA item : item = 1)\n"

deriving instance ToExpr for Resolution.Fixity
deriving instance ToExpr for Resolution.Name
deriving instance ToExpr for Step
deriving instance ToExpr for Site
deriving instance ToExpr for BindingId

private partial def quoteTerm (term : Sequences.SelectSeq.Expr) : TermElabM Lean.Expr := do
  let ctor := fun name => mkApp2 (mkConst name) (mkConst ``Sequences.SelectSeq.signature)
    (mkConst ``Fragment.collections)
  match term with
  | .flexible id => return mkApp (ctor ``Term.flexible) (toExpr id)
  | .witness slot => return mkApp (ctor ``Term.witness) (toExpr slot)
  | .numeral n => return mkApp (ctor ``Term.numeral) (toExpr n)
  | .eq negated lhs rhs =>
    return mkApp3 (ctor ``Term.eq) (toExpr negated) (← quoteTerm lhs) (← quoteTerm rhs)
  | .tuple _ items =>
    let enabled ← Meta.mkEqRefl (mkConst ``Fragment.collections)
    let values ← Meta.mkListLit (ctor ``DataElab.Term) (← items.mapM quoteTerm)
    return mkApp2 (ctor ``Term.tuple) enabled values
  | _ => throwError "unexpected expanded SelectSeq term: {reprStr term}"

/-- Reify the accepted certificate after checking its complete expanded
terms, including the caller variables, captured binding and element slot. -/
private def quoteCall (call : CheckedCall) (unit : Nat) : TermElabM Lean.Expr := do
  let path := if unit == 4 || unit == 5 then [.unit unit, .body, .body] else [.unit unit, .body]
  unless call.site == ⟨root, path⟩ do throwError "wrong SelectSeq callsite"
  if unit != 6 then
    let .flexible sequence := call.input | throwError "expected caller sequence variable"
    let .eq false (.witness witness) (.flexible target) := call.test
      | throwError "expected comparison with the captured variable, got {reprStr call.test}"
    unless sequence == seq && target == wanted && witness == call.elementSlot do
      throwError "expanded SelectSeq call uses different bindings"
  let scope ← Meta.mkEqRefl (toExpr true)
  return mkAppN (mkConst ``CheckedCall.mk) #[toExpr call.site, ← quoteTerm call.input,
    toExpr call.elementSlot, ← quoteTerm call.test, scope, scope]

private def emitCall (unit : Nat) : TermElabM Lean.Expr := do
  match ← checkFixture (← standards) accepted unit with
  | .ok call => quoteCall call unit
  | .error error => throwError "SelectSeq fixture at unit {unit}: {reprStr error}"

run_cmd Elab.Command.liftTermElabM do
  let pinned ← standards
  let f := fun body unit => checkFixture pinned body unit
  let standard := "EXTENDS Sequences\n"
  let fake ← parse "Sequences" "SelectSeq(s, Test(_)) == << >>"
  let fakeId := "fixture/Sequences"
  let .error (.wrongOrigin _ id) ←
      checkFixture pinned (standard ++ "Out == SelectSeq(<<TRUE>>, LAMBDA item : item)") 0
        [("Sequences", fakeId)] [(fakeId, .parsed fake [])]
    | throwError "a different module named Sequences supplied SelectSeq"
  unless id == .declared ⟨fakeId, [.unit 0]⟩ do throwError "unexpected rejected origin"
  let .error (.resolution ⟨_, .duplicateModuleId _⟩) ←
      checkFixture pinned (standard ++ "Out == SelectSeq(<<TRUE>>, LAMBDA item : item)") 0
        [("Sequences", Sequences.sequencesId)] [(Sequences.sequencesId, .parsed fake [])]
    | throwError "a caller dependency replaced the reserved standard module"
  let .error (.wrongOrigin ..) ← f
      "SelectSeq(s, Test(_)) == << >>\nOut == SelectSeq(<<TRUE>>, LAMBDA item : item)" 1
    | throwError "a root declaration named SelectSeq was interpreted as standard"
  let .error (.resolution ⟨_, .arityMismatch _ 2 1⟩) ← f (standard ++ "Out == SelectSeq(<<TRUE>>)") 0
    | throwError "expected the resolver to reject the call arity"
  let .error (.resolution ⟨_, .operatorArgumentMismatch 1 _⟩) ←
      f (standard ++ "Keep(x,y) == x = y\nOut == SelectSeq(<<TRUE>>, Keep)") 1
    | throwError "expected the resolver to reject the actual arity"
  let .error (.resolution ⟨_, .expectedOperatorArgument 1⟩) ←
      f (standard ++ "Out == SelectSeq(<<TRUE>>, <<TRUE>>)") 0
    | throwError "expected the resolver to reject an expression in the operator slot"
  let .error (.resolution ⟨_, .unknownName _⟩) ←
      f (standard ++ "Out == SelectSeq(<<TRUE>>, Missing)") 0
    | throwError "expected an unbound actual to fail resolution"
  let .error (.notClosedState _) ←
      f (standard ++ "VARIABLE s\nOut == SelectSeq(s, LAMBDA item : item = s')") 1
    | throwError "expected a primed actual to fail state admission"
  let .error (.lowering ⟨_, .unsupported .literal⟩) ←
      f (standard ++ "Out == SelectSeq(<<TRUE>>, LAMBDA item : item = 1.0)") 0
    | throwError "expected unsupported predicate syntax to fail lowering"
  -- A Naturals operator is a tool stub here (`a > b == a = b`), so the
  -- empty-signature adapter rejects it instead of lowering `item = 1`.
  let .error (.toolStub _ stub) ←
      checkFixture pinned ("EXTENDS Naturals, Sequences\nOut == SelectSeq(<<1, 2>>, LAMBDA item : item > 1)")
        0 [("Naturals", Sequences.naturalsId), ("Sequences", Sequences.sequencesId)]
    | throwError "expected the adapter to reject the Naturals > stub"
  unless stub == .declared ⟨Sequences.naturalsId, [.unit 6]⟩ do throwError "unexpected rejected stub"
  logInfo "Native SelectSeq call origin, arity, scope, stub and unsupported controls passed"

end

private def named : CheckedCall := by_elab emitCall 3
private def lambda : CheckedCall := by_elab emitCall 4
private def localNamed : CheckedCall := by_elab emitCall 5
private def concrete : CheckedCall := by_elab emitCall 6

universe u

private noncomputable def keeps (v : Valuation Value.{u}) (x : Value.{u}) : Bool :=
  open Classical in decide (x = v.flexible wanted)

theorem parsed_named_eval (policy : Tagged.Policy.{u}) (invalid : Tagged.CollectionPolicy.{u})
    (valuation : Valuation Value.{u}) (xs : List Value.{u}) (input : valuation.flexible seq = .tuple xs) :
    named.eval policy invalid valuation = some (.tuple (xs.filter (keeps valuation))) := by
  rw [← selectSeqPrefix_eq_filter]
  apply CheckedCall.eval_eq_reference
  · simpa [named, CheckedCall.evalInput, Term.eval] using input
  · intro x _
    by_cases h : x = valuation.flexible wanted <;>
      simp [named, CheckedCall.evalTest, Term.eval, Booleans.ofProp, Tagged.Policy.booleans, keeps, h]

theorem parsed_captures (policy : Tagged.Policy.{u}) (invalid : Tagged.CollectionPolicy.{u})
    (valuation : Valuation Value.{u}) :
    lambda.eval policy invalid valuation = named.eval policy invalid valuation ∧
      localNamed.eval policy invalid valuation = named.eval policy invalid valuation := ⟨rfl, rfl⟩

theorem parsed_concrete_eval (policy : Tagged.Policy.{u}) (invalid : Tagged.CollectionPolicy.{u})
    (valuation : Valuation Value.{u}) :
    concrete.eval policy invalid valuation = some (.tuple [.integer 1, .integer 1]) := by
  classical
  let keep (x : Value.{u}) : Bool := decide (x = .integer 1)
  have test (x : Value.{u}) : concrete.evalTest policy invalid valuation x = .boolean (keep x) := by
    by_cases h : x = Value.integer 1 <;>
      simp [concrete, CheckedCall.evalTest, Term.eval, Booleans.ofProp, Tagged.Policy.booleans, keep, h,
        Tagged.Policy.collectionOperations, Tagged.Policy.operations]
  have input : concrete.evalInput policy invalid valuation =
      .tuple [.integer 1, .integer 2, .integer 1, .integer 3] := rfl
  rw [CheckedCall.eval, input, Value.selectSeq_tuple _ keep _ (fun x _ => test x)]
  simp [keep, Value.integer_injective.eq_iff]

theorem selectSeq_order_and_duplicates (x y z : Value.{u}) (keep : Value.{u} → Bool)
    (hx : keep x = true) (hy : keep y = false) (hz : keep z = true) :
    (Value.tuple [x, y, z, x]).selectSeq (fun v => .boolean (keep v)) = some (.tuple [x, z, x]) := by
  rw [Value.selectSeq_tuple _ keep _ (fun _ _ => rfl)]
  simp [hx, hy, hz]

theorem selectSeq_empty (test : Value.{u} → Value.{u}) :
    (Value.tuple []).selectSeq test = some (.tuple []) :=
  Value.selectSeq_tuple test (fun _ => false) [] (by simp)

theorem selectSeq_reject_all (xs : List Value.{u}) :
    (Value.tuple xs).selectSeq (fun _ => .boolean false) = some (.tuple []) := by
  rw [Value.selectSeq_tuple _ (fun _ => false) _ (fun _ _ => rfl)]
  have empty : xs.filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
  rw [empty]

theorem selectSeq_invalid_test (x : Value.{u}) :
    (Value.tuple [x]).selectSeq (fun _ => .integer 0) = none :=
  Value.selectSeq_nonboolean (x := x) _ _ (by simp) (Value.integer_ne_boolean 0)

theorem selectSeq_invalid_sequence (test : Value.{u} → Value.{u}) :
    (Value.integer 0).selectSeq test = none := by
  apply Value.selectSeq_nonsequence
  rw [Value.asSequence_eq_none]
  rintro ⟨graph, eq, _⟩
  have h := Value.asFunction_function graph
  rw [eq, Value.asFunction_integer] at h
  cases h

open Lean in
run_cmd do
  let names := [``check, ``CheckedCall.eval_eq_reference, ``Value.selectSeq_reference,
    ``Value.selectSeq_tuple, ``selectSeqPrefix_eq_filter, ``selectSeqPrefix_snoc, ``parsed_named_eval,
    ``parsed_captures, ``parsed_concrete_eval, ``selectSeq_order_and_duplicates, ``selectSeq_empty,
    ``selectSeq_reject_all, ``selectSeq_invalid_test, ``selectSeq_invalid_sequence]
  for name in names do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  logInfo m!"Axiom audit passed for {names.length} SelectSeq declarations"

end Silmaril.Logic.Temporal.TLA.SourceAcceptance.SelectSeq
