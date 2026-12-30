module

public import Silmaril.Logic.Temporal.TLA.DataElab.RealSource.Thms
public import Lean
public meta import Lean
meta import Silmaril.Logic.Temporal.TLA.DataElab.RealSource.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs

namespace Silmaril.Logic.Temporal.TLA.SourceAcceptance.ExactDecimals

open DataElab DataElab.Tagged DataElab.RealSource Data.Tagged Resolution

private abbrev RealTerm := DataElab.Term RealSource.signature
private meta abbrev root : ModuleId := "fixture/ExactDecimals"
private meta abbrev unitId (id : ModuleId) (i : Nat) : BindingId := .declared ⟨id, [.unit i]⟩
private meta abbrev memberId (id : ModuleId) (i : Nat) : BindingId := .declared ⟨id, [.member i]⟩
private meta abbrev realImports : ImportMap := [("Reals", realsId)]

meta section

open Lean
open Elab.Term (TermElabM)

deriving instance ToExpr for Resolution.Fixity
deriving instance ToExpr for Resolution.Name
deriving instance ToExpr for Step
deriving instance ToExpr for Site
deriving instance ToExpr for BindingId

private def parse (text : String) : TermElabM Surface.Module :=
  ofExcept ((Surface.Parser.parseModule text).mapError reprStr)

private def readPinned (directory : System.FilePath) (name : String) : TermElabM Surface.Module := do
  let source ← parse (← IO.FS.readFile (directory / (name ++ ".tla")))
  unless source.name == name do throwError "expected standard module {name}"
  return source

private def resolveGraph (source : Surface.Module) (imports : ImportMap) (libraries : Registry) :
    TermElabM CheckedRegistry :=
  ofExcept ((resolveWith .core ((root, .parsed source imports) :: libraries) root).mapError reprStr)

private def checkedModule (registry : CheckedRegistry) (id : ModuleId) : TermElabM CheckedModule :=
  match registry.moduleAt id with
  | some checked => pure checked
  | none => throwError "missing module {id}"

private def fixture : TermElabM Surface.Module := do
  parse (← IO.FS.readFile "tests/semantics/tla-real-source/ExactDecimals.tla")

private def requireReference (registry : CheckedRegistry) (path : Path) (expected : BindingId) :
    TermElabM Unit := do
  let checked ← checkedModule registry root
  unless checked.referenceAt path == some ⟨expected, .application⟩ do
    throwError "unexpected reference at {reprStr path}: {reprStr (checked.referenceAt path)}"

private def requireUses (registry : CheckedRegistry) (declaration : ModuleId → Nat → BindingId) :
    TermElabM Unit := do
  requireReference registry [.unit 1, .body, .operand 1] (declaration realsId 1)
  requireReference registry [.unit 11, .body, .operand 1] (declaration realsId 0)
  requireReference registry [.unit 12, .body, .operand 1] (declaration IntegerSource.integersId 0)
  requireReference registry [.unit 7, .body] (declaration IntegerSource.naturalsId 10)
  requireReference registry [.unit 14, .body] (declaration realsId 2)

-- Compare the complete resolved pinned modules with the signature projection.
run_cmd Elab.Command.liftTermElabM do
  let some directory ← IO.getEnv "SILMARIL_TLA_REAL_FIXTURES"
    | throwError "stage the pinned sources with tla-real-source/check.py"
  unless (← IO.getEnv "SILMARIL_TLA_REAL_REVISION") == some IntegerSource.revision do
    throwError "unexpected TLA+ revision"
  let naturals ← readPinned directory "Naturals"
  let integers ← readPinned directory "Integers"
  let reals ← readPinned directory "Reals"
  let source ← fixture
  let full ← resolveGraph source realImports
    [(IntegerSource.naturalsId, .parsed naturals []),
      (IntegerSource.integersId, .parsed integers [("Naturals", IntegerSource.naturalsId)]),
      (realsId, .parsed reals [("Integers", IntegerSource.integersId)])]
  let projected ← resolveGraph source realImports RealSource.inputs
  let expected : List (ModuleId × List (Resolution.Name × Nat)) :=
    (IntegerSource.members.map fun (id, ops) => (id, ops.map fun (n, p) => (n, p.arity))) ++
      [(realsId, RealSource.members.map fun (n, arity, _) => (n, arity))]
  for (id, operators) in expected do
    let original ← checkedModule full id
    let view ← checkedModule projected id
    unless original.source.map (·.units.length) == some operators.length &&
        view.source.isNone && original.imports == view.imports &&
        original.exports.length == view.exports.length do
      throwError "unexpected source units, imports or exports for {id}"
    for ((name, arity), index) in operators.zipIdx do
      let slots := List.replicate arity Slot.expression
      let originalId := unitId id index
      let projectedId := memberId id index
      unless original.bindingAt name == some ⟨originalId, name.canonical, .operator, slots, false⟩ &&
          view.bindingAt name == some ⟨projectedId, name.canonical, .operator, slots, false⟩ &&
          (RealSource.operatorAt originalId).isNone do
        throwError "unexpected declaration identity or shape for {reprStr name} in {id}"
  unless RealSource.operatorAt (memberId realsId 0) == some (.inr .reals) &&
      RealSource.operatorAt (memberId realsId 1) == some (.inr .div) &&
      RealSource.operatorAt (memberId realsId 2) == some (.inr .infinity) do
    throwError "unexpected Reals interpretation table"
  requireUses full unitId
  requireUses projected memberId
  let levels ← ofExcept ((Levels.check projected (RealSource.levels projected)).mapError reprStr)
  for index in List.range 15 do
    unless (levels.operatorAt (unitId root index)).map (·.result.floor) == some .constant do
      throwError "unexpected level for unit {index}"
  logInfo "Pinned declarations, projected identities, resolver uses and constant levels checked"

private def lowerFixture (index : Nat) : TermElabM (Except Endpoints.Diagnostic RealTerm) := do
  let registry ← resolveGraph (← fixture) realImports RealSource.inputs
  return (RealSource.lowerState registry 32 (unitId root index)).map (·.term)

-- Infinity lowers to its pinned identity, the nullary Reals member 2.
run_cmd Elab.Command.liftTermElabM do
  match ← lowerFixture 14 with
  | .ok (.external id 0 _ []) =>
    unless id == memberId realsId 2 do throwError "wrong Infinity identity"
  | result => throwError "expected Infinity to lower, got {reprStr (result.map (fun _ => ()))}"
  logInfo "Infinity lowers to its attested identity"

-- The integer profile keeps rejecting decimal literals.
run_cmd Elab.Command.liftTermElabM do
  let source ← parse r"
---- MODULE IntegerOnly ----
EXTENDS Integers
Half == 0.5
====
"
  let registry ← resolveGraph source [("Integers", IntegerSource.integersId)] IntegerSource.inputs
  match IntegerSource.lowerState registry 32 (unitId root 0) with
  | .error (.lowering ⟨⟨home, path⟩, .unsupported .literal⟩) =>
    unless home == root && path == [.unit 0, .body] do throwError "wrong literal diagnostic site"
  | _ => throwError "expected the integer profile to reject a decimal"
  logInfo "Integer profile rejects decimals"

-- Quote the actual lowered term for kernel-checked equations.
private partial def quoteTerm (term : RealTerm) : TermElabM Lean.Expr := do
  let sig := mkConst ``RealSource.signature
  let core := mkConst ``Fragment.core
  let node := fun ctor args => mkAppN (mkApp2 (mkConst ctor) sig core) args
  match term with
  | .numeral n => return node ``DataElab.Term.numeral #[toExpr n]
  | .boolean b => return node ``DataElab.Term.boolean #[toExpr b]
  | .eq negated l r => return node ``DataElab.Term.eq #[toExpr negated, ← quoteTerm l, ← quoteTerm r]
  | .mem negated l r => return node ``DataElab.Term.mem #[toExpr negated, ← quoteTerm l, ← quoteTerm r]
  | .external id arity _ args =>
    let .declared site := id | throwError "unexpected external identity {reprStr id}"
    let moduleId ←
      if site.moduleId == IntegerSource.naturalsId then pure (mkConst ``IntegerSource.naturalsId)
      else if site.moduleId == IntegerSource.integersId then pure (mkConst ``IntegerSource.integersId)
      else if site.moduleId == realsId then pure (mkConst ``realsId)
      else throwError "unexpected external module {site.moduleId}"
    let key := mkApp (mkConst ``BindingId.declared)
      (mkApp2 (mkConst ``Site.mk) moduleId (toExpr site.path))
    let admitted ← Meta.mkEq (mkApp sig key) (toExpr (some arity))
    let proof ← Elab.Term.elabTerm (← `(by decide)) (some admitted)
    let values ← Meta.mkListLit (mkApp2 (mkConst ``DataElab.Term) sig core) (← args.mapM quoteTerm)
    return node ``DataElab.Term.external #[key, toExpr arity, proof, values]
  | _ => throwError "unexpected real term {reprStr term}"

private def emitReal (index : Nat) : TermElabM Lean.Expr := do
  quoteTerm (← ofExcept ((← lowerFixture index).mapError reprStr))

private def lookalike : TermElabM Surface.Module := parse r"
---- MODULE Lookalike ----
a / b == 42
Decimal == 1.25
Division == 5 / 4
====
"

private def emitLookalike (index : Nat) : TermElabM Lean.Expr := do
  let registry ← resolveGraph (← lookalike) [] []
  requireReference registry [.unit 2, .body] (unitId root 0)
  let checked ← ofExcept ((RealSource.lowerState registry 32 (unitId root index)).mapError reprStr)
  quoteTerm checked.term

end

private noncomputable def eval (policy : Policy.{0}) (valuation : Valuation Value.{0})
    (term : RealTerm) : Value.{0} :=
  term.eval policy.operations policy.booleans (external policy) valuation (fun _ => Value.set .empty)

private theorem div_nat (p : Unspecified.{0}) (a b : Nat) (hb : b ≠ 0) :
    Value.div p (Value.integer (Int.ofNat a)) (Value.integer (Int.ofNat b)) =
      Value.real ((a : ℝ) / b) := by
  rw [Value.div_integer p _ _ (by simpa using hb)]
  simp

private theorem integer_nat (n : Nat) : Value.integer.{0} (Int.ofNat n) = Value.real (n : ℝ) := by
  rw [← Value.real_intCast]
  simp

variable (policy : Policy.{0}) (valuation : Valuation Value.{0})

-- Check the fixed operator lookups once rather than reducing the table
-- again at each invocation of the simplifier.
private theorem op_div : operatorAt (memberId realsId 1) = some (.inr .div) := rfl
private theorem op_reals : operatorAt (memberId realsId 0) = some (.inr .reals) := rfl
private theorem op_integers :
    operatorAt (memberId IntegerSource.integersId 0) = some (.inl .integers) := rfl
private theorem op_quotient :
    operatorAt (memberId IntegerSource.naturalsId 10) = some (.inl .quotient) := rfl

macro "simpReal" : tactic =>
  `(tactic| simp only [eval, DataElab.Term.eval, DataElab.Term.evalList, Policy.numeral_eq,
    external_real_apply _ op_div, external_real_apply _ op_reals,
    external_integer_apply _ op_integers, external_integer_apply _ op_quotient,
    div_apply, reals_apply, Policy.integers_apply, Policy.quotient_apply, Policy.mem_value,
    Bool.false_eq_true, ite_false])

theorem parsed_one : eval policy valuation (by_elab emitReal 0) = Value.boolean true := by
  simpReal
  rw [div_nat _ _ _ (by decide), integer_nat, Value.real_injective.eq_iff]
  norm_num
  rfl

theorem parsed_quarter : eval policy valuation (by_elab emitReal 1) = Value.boolean true := by
  simpReal
  rw [div_nat _ _ _ (by decide), div_nat _ _ _ (by decide), Value.real_injective.eq_iff]
  norm_num
  rfl

theorem parsed_trailing_zero : eval policy valuation (by_elab emitReal 2) = Value.boolean true := by
  simpReal
  rw [div_nat _ _ _ (by decide), div_nat _ _ _ (by decide), Value.real_injective.eq_iff]
  norm_num
  rfl

theorem parsed_leading_zero : eval policy valuation (by_elab emitReal 3) = Value.boolean false := by
  simpReal
  rw [div_nat _ _ _ (by decide), div_nat _ _ _ (by decide), Value.real_injective.eq_iff]
  norm_num
  rfl

theorem parsed_unequal : eval policy valuation (by_elab emitReal 4) = Value.boolean false := by
  simpReal
  rw [div_nat _ _ _ (by decide), integer_nat, Value.real_injective.eq_iff]
  norm_num
  rfl

/-- Both sides lower to the same attested division of numerals. -/
theorem parsed_thousandth : eval policy valuation (by_elab emitReal 5) = Value.boolean true := by
  simpReal
  exact Booleans.ofProp_true _

theorem parsed_exact_quotient : eval policy valuation (by_elab emitReal 6) = Value.boolean true := by
  simpReal
  rw [div_nat _ _ _ (by decide), integer_nat, Value.real_injective.eq_iff]
  norm_num
  rfl

/-- `1.0` is the integer `1`, so the integer quotient applies. -/
theorem parsed_integral_decimal : eval policy valuation (by_elab emitReal 7) = Value.integer 1 := by
  simpReal
  rw [div_nat _ _ _ (by decide), show ((10 : Nat) : ℝ) / (10 : Nat) = ((1 : Int) : ℝ) by norm_num,
    Value.real_intCast, Value.quotient_integer _ _ _ (by decide)]
  rfl

/-- `2.5` is outside the integer operations' domain. -/
theorem parsed_fractional_dividend :
    eval policy valuation (by_elab emitReal 8) =
      policy.numeric .quotient [Value.real (5 / 2), Value.integer 2] := by
  simpReal
  rw [div_nat _ _ _ (by decide), show ((25 : Nat) : ℝ) / (10 : Nat) = 5 / 2 by norm_num]
  refine Value.quotient_bad_left _ (Value.asInt_real_of_not_integral fun n h => ?_)
  have h2 : (2 * n : ℝ) = 5 := by rw [h]; norm_num
  have : (2 * n : ℤ) = 5 := by exact_mod_cast h2
  omega

theorem parsed_division_policy :
    eval policy valuation (by_elab emitReal 9) =
        policy.numeric .div [Value.integer 1, Value.integer 0] ∧
      eval policy valuation (by_elab emitReal 10) =
        policy.numeric .div [Value.boolean true, Value.integer 2] := by
  simpReal
  exact ⟨Value.div_zero _ _, Value.div_bad_left _ (Value.asReal_boolean _)⟩

theorem parsed_membership :
    eval policy valuation (by_elab emitReal 11) = Value.boolean true ∧
      eval policy valuation (by_elab emitReal 12) = Value.boolean false ∧
      eval policy valuation (by_elab emitReal 13) = Value.boolean true := by
  simpReal
  refine ⟨?_, ?_, ?_⟩
  · rw [div_nat _ _ _ (by decide), Value.mem_set, SetData.mem_reals]
    simp only [exists_apply_eq_apply, Booleans.ofProp_true]
    rfl
  · rw [div_nat _ _ _ (by decide), Value.mem_set, SetData.mem_integers]
    have : ¬ ∃ n : Int, Value.integer n = Value.real ((125 : Nat) / (100 : Nat) : ℝ) := by
      rintro ⟨n, h⟩
      have h := (Value.real_eq_integer_iff.mp h.symm)
      have h4 : (4 * n : ℝ) = 5 := by rw [← h]; norm_num
      have : (4 * n : ℤ) = 5 := by exact_mod_cast h4
      omega
    rw [eq_false this, Booleans.ofProp_false]
    rfl
  · rw [Value.mem_set, SetData.mem_reals, eq_true (show ∃ r : ℝ, Value.real r =
      Value.integer (Int.ofNat 7) from ⟨7, Value.real_intCast 7⟩), Booleans.ofProp_true]
    rfl

/-- `Infinity` is the designated value outside `Real`
(the `RealInfinity` gate checks its order). -/
theorem parsed_infinity : eval policy valuation (by_elab emitReal 14) = Value.infinity := by
  simp only [eval, DataElab.Term.eval, DataElab.Term.evalList,
    external_real_apply _ (id := memberId realsId 2) (op := .infinity) rfl, infinity_apply]

/-- A local `/` expands its own body; decimals keep the attested denotation. -/
theorem parsed_lookalike :
    eval policy valuation (by_elab emitLookalike 1) = Value.decimal 1 ['2', '5'] ∧
      eval policy valuation (by_elab emitLookalike 2) = Value.integer 42 := by
  refine ⟨?_, rfl⟩
  exact eval_decimalTerm policy rfl valuation _

open Lean in
run_cmd do
  let declarations := [``RealSource.lowerState, ``RealSource.external,
    ``Value.real_injective, ``Value.real_intCast, ``Value.asReal_integer,
    ``Value.div_real, ``Value.div_integer_of_dvd, ``Value.decimal_zeros, ``Value.decimal_eq_div,
    ``Decimal.value_append_zero, ``SetData.integer_mem_reals, ``RealSource.eval_decimalTerm,
    ``parsed_one, ``parsed_quarter, ``parsed_trailing_zero, ``parsed_leading_zero,
    ``parsed_unequal, ``parsed_thousandth, ``parsed_exact_quotient, ``parsed_integral_decimal,
    ``parsed_fractional_dividend, ``parsed_division_policy, ``parsed_membership,
    ``parsed_infinity, ``parsed_lookalike]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  logInfo m!"Transitive axiom audit passed for {declarations.length} real declarations"

end Silmaril.Logic.Temporal.TLA.SourceAcceptance.ExactDecimals
