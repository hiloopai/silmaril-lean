module

public import Silmaril.Logic.Temporal.TLA.DataElab.IntegerSource.Defs
public import Silmaril.Logic.Temporal.TLA.DataElab.Tagged.Thms
public import Lean
public meta import Lean
meta import Silmaril.Logic.Temporal.TLA.DataElab.IntegerSource.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs

namespace Silmaril.Logic.Temporal.TLA.SourceAcceptance.IntegerArithmetic

open DataElab DataElab.Tagged DataElab.IntegerSource Data.Tagged Resolution

private abbrev IntegerTerm := DataElab.Term signature
private meta abbrev root : ModuleId := "fixture/IntegerArithmetic"
private meta abbrev unitId (id : ModuleId) (i : Nat) : BindingId := .declared ⟨id, [.unit i]⟩
private meta abbrev memberId (id : ModuleId) (i : Nat) : BindingId := .declared ⟨id, [.member i]⟩
private meta abbrev integerImports : ImportMap := [("Integers", integersId)]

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
  parse (← IO.FS.readFile "tests/semantics/tla-integer-source/IntegerArithmetic.tla")

private def requireReference (registry : CheckedRegistry) (path : Path) (expected : BindingId) :
    TermElabM Unit := do
  let checked ← checkedModule registry root
  unless checked.referenceAt path == some ⟨expected, .application⟩ do
    throwError "unexpected reference at {reprStr path}: {reprStr (checked.referenceAt path)}"

private def requireUses (registry : CheckedRegistry) (declaration : ModuleId → Nat → BindingId) :
    TermElabM Unit := do
  requireReference registry [.unit 1, .body] (declaration naturalsId 10)
  requireReference registry [.unit 1, .body, .operand 0] (declaration integersId 1)
  requireReference registry [.unit 1, .body, .operand 0, .operand 0] (declaration naturalsId 4)
  requireReference registry [.unit 2, .body] (declaration naturalsId 9)
  requireReference registry [.unit 16, .body] (declaration integersId 1)
  requireReference registry [.unit 16, .body, .operand 0] (declaration naturalsId 10)

-- Compare the complete resolved pinned modules with the signature projection.
run_cmd Elab.Command.liftTermElabM do
  let some directory ← IO.getEnv "SILMARIL_TLA_INTEGER_FIXTURES"
    | throwError "stage the pinned sources with tla-integer-source/check.py"
  unless (← IO.getEnv "SILMARIL_TLA_INTEGER_REVISION") == some revision do
    throwError "unexpected TLA+ revision"
  let naturals ← readPinned directory "Naturals"
  let integers ← readPinned directory "Integers"
  let source ← fixture
  let full ← resolveGraph source integerImports
    [(naturalsId, .parsed naturals []), (integersId, .parsed integers [("Naturals", naturalsId)])]
  let projected ← resolveGraph source integerImports inputs
  for (id, operators) in members do
    let original ← checkedModule full id
    let view ← checkedModule projected id
    unless original.source.map (·.units.length) == some operators.length &&
        view.source.isNone && original.imports == view.imports &&
        original.exports.length == view.exports.length do
      throwError "unexpected source units, imports or exports for {id}"
    for ((name, primitive), index) in operators.zipIdx do
      let slots := List.replicate primitive.arity Slot.expression
      let originalId := unitId id index
      let projectedId := memberId id index
      unless original.bindingAt name == some ⟨originalId, name.canonical, .operator, slots, false⟩ &&
          view.bindingAt name == some ⟨projectedId, name.canonical, .operator, slots, false⟩ &&
          operatorAt originalId == none && operatorAt projectedId == some primitive do
        throwError "unexpected declaration identity or shape for {reprStr name} in {id}"
  requireUses full unitId
  requireUses projected memberId
  let levels ← ofExcept ((Levels.check projected (IntegerSource.levels projected)).mapError reprStr)
  unless (levels.operatorAt (unitId root 1)).map (·.result.floor) == some .constant &&
      (levels.operatorAt (unitId root 6)).map (·.result.floor) == some .state do
    throwError "unexpected arithmetic result levels"
  logInfo "Pinned declarations, projected identities, resolver uses and result levels checked"

private def lookalike : TermElabM Surface.Module := parse r"
---- MODULE Lookalike ----
a ^ b == 19
a \div b == 42
a % b == 23
Quotient == 8 \div 3
Power == 2^3
Remainder == 8 % 3
====
"

-- A same-named external declaration under a foreign ID lacks an interpretation.
run_cmd Elab.Command.liftTermElabM do
  let source ← parse r"
---- MODULE ForeignClient ----
EXTENDS Naturals
Quotient == 8 \div 3
====
"
  let foreignId : ModuleId := "foreign/Naturals"
  let some naturals := inputs.lookup naturalsId | throwError "missing Naturals signature"
  let registry ← resolveGraph source [("Naturals", foreignId)] [(foreignId, naturals)]
  let id := memberId foreignId 10
  requireReference registry [.unit 0, .body] id
  match lowerDefinition registry signature 32 (unitId root 0) with
  | .error ⟨⟨home, path⟩, .missingPrimitive rejected⟩ =>
    unless home == root && path == [.unit 0, .body] && rejected == id do
      throwError "wrong missing-primitive diagnostic"
  | result => throwError "expected an unadmitted declaration, got {reprStr (result.map (·.term))}"
  logInfo "Foreign same-named external rejected at its exact call site"

-- Quote the actual lowered term for kernel-checked equations.
private partial def quoteTerm (term : IntegerTerm) : TermElabM Lean.Expr := do
  let sig := mkConst ``signature
  let core := mkConst ``Fragment.core
  let node := fun ctor args => mkAppN (mkApp2 (mkConst ctor) sig core) args
  match term with
  | .numeral n => return node ``DataElab.Term.numeral #[toExpr n]
  | .boolean b => return node ``DataElab.Term.boolean #[toExpr b]
  | .flexible id => return node ``DataElab.Term.flexible #[toExpr id]
  | .ite condition yes no =>
    return node ``DataElab.Term.ite #[← quoteTerm condition, ← quoteTerm yes, ← quoteTerm no]
  | .external id arity _ args =>
    let .declared site := id | throwError "unexpected external identity {reprStr id}"
    let moduleId ←
      if site.moduleId == naturalsId then pure (mkConst ``naturalsId)
      else if site.moduleId == integersId then pure (mkConst ``integersId)
      else throwError "unexpected external module {site.moduleId}"
    let key := mkApp (mkConst ``BindingId.declared)
      (mkApp2 (mkConst ``Site.mk) moduleId (toExpr site.path))
    let admitted ← Meta.mkEq (mkApp sig key) (toExpr (some arity))
    let proof ← Elab.Term.elabTerm (← `(by decide)) (some admitted)
    let values ← Meta.mkListLit (mkApp2 (mkConst ``DataElab.Term) sig core) (← args.mapM quoteTerm)
    return node ``DataElab.Term.external #[key, toExpr arity, proof, values]
  | _ => throwError "unexpected arithmetic term {reprStr term}"

private def emitInteger (index : Nat) : TermElabM Lean.Expr := do
  let registry ← resolveGraph (← fixture) integerImports inputs
  let checked ← ofExcept ((IntegerSource.lowerState registry 32 (unitId root index)).mapError reprStr)
  quoteTerm checked.term

private def emitLookalike (index declaration : Nat) : TermElabM Lean.Expr := do
  let registry ← resolveGraph (← lookalike) [] []
  let id := unitId root declaration
  requireReference registry [.unit index, .body] id
  unless operatorAt id == none do throwError "local body received a standard interpretation"
  let checked ← ofExcept ((IntegerSource.lowerState registry 32 (unitId root index)).mapError reprStr)
  quoteTerm checked.term

end

private noncomputable def eval (policy : Policy.{0}) (valuation : Valuation Value.{0})
    (term : IntegerTerm) : Value.{0} :=
  term.eval policy.operations policy.booleans (external policy) valuation (fun _ => Value.set .empty)

open Classical in
private noncomputable def selectBranch (B : Booleans Value.{0}) (guard yes no : Value.{0}) :
    Value.{0} :=
  if B.IsBoolean guard then
    if B.holds guard then yes else no
  else B.invalid .conditional [guard, yes, no]

private theorem eval_ite (policy : Policy.{0}) (valuation : Valuation Value.{0})
    (condition yes no : IntegerTerm) :
    eval policy valuation (.ite condition yes no) = selectBranch policy.booleans
      (eval policy valuation condition) (eval policy valuation yes) (eval policy valuation no) :=
  rfl

private theorem guard_value (policy : Policy.{0}) (d : Int) :
    Value.lt policy.numeric (Value.integer (Int.ofNat 0)) (Value.integer d) =
      policy.booleans.ofProp (0 < d) := by
  change Value.lt policy.numeric (Value.integer 0) (Value.integer d) = _
  rw [policy.ofProp_eq, Value.lt, Value.le_integer, Value.isTrue_ofProp, ne_eq,
    Value.integer_injective.eq_iff]
  congr 1
  apply propext
  omega

private theorem call (policy : Policy.{0}) {id : BindingId} {op : NumericPrimitive} {arity : Nat}
    (found : operatorAt id = some op) (admitted : signature id = some arity) (args : List Value.{0}) :
    (external policy id arity admitted).apply args = (policy.primitive op).apply args :=
  policy.external_apply operatorAt found admitted args

variable (policy : Policy.{0}) (valuation : Valuation Value.{0})

-- After `eval_ite`, these five equations cover the remaining terms.
-- Using `rfl` here avoids generating the full mutual evaluator’s
-- equation theorems in this standalone fixture.
private theorem eval_numeral (n : Nat) :
    eval policy valuation (.numeral n) = Value.integer (Int.ofNat n) := rfl

private theorem eval_boolean (b : Bool) :
    eval policy valuation (.boolean b) =
      (if b then policy.booleans.trueValue else policy.booleans.falseValue) := rfl

private theorem eval_flexible (id : BindingId) :
    eval policy valuation (.flexible id) = valuation.flexible id := rfl

private theorem eval_unary (id : BindingId) (h : signature id = some 1) (x : IntegerTerm) :
    eval policy valuation (.external id 1 h [x]) =
      (external policy id 1 h).apply [eval policy valuation x] := rfl

private theorem eval_binary (id : BindingId) (h : signature id = some 2) (x y : IntegerTerm) :
    eval policy valuation (.external id 2 h [x, y]) =
      (external policy id 2 h).apply [eval policy valuation x, eval policy valuation y] := rfl

-- Prove each operator lookup once for all ten `simpInteger` calls.
private theorem op_quotient : operatorAt (memberId naturalsId 10) = some .quotient := rfl
private theorem op_modulo : operatorAt (memberId naturalsId 9) = some .modulo := rfl
private theorem op_pow : operatorAt (memberId naturalsId 4) = some .pow := rfl
private theorem op_mul : operatorAt (memberId naturalsId 3) = some .mul := rfl
private theorem op_gt : operatorAt (memberId naturalsId 6) = some .gt := rfl
private theorem op_intNeg : operatorAt (memberId integersId 1) = some .intNeg := rfl

macro "simpInteger" : tactic =>
  `(tactic| simp only [eval_numeral, eval_boolean, eval_flexible, eval_unary, eval_binary,
    call _ op_quotient, call _ op_modulo, call _ op_pow, call _ op_mul,
    call _ op_gt, call _ op_intNeg,
    Policy.quotient_apply, Policy.modulo_apply, Policy.pow_apply, Policy.intNeg_apply,
    Policy.gt_apply, Policy.mul_apply, Value.intNeg_integer, Value.mul_integer,
    Bool.true_eq, Bool.false_eq_true, ite_true, ite_false])

theorem parsed_quotient :
    eval policy valuation (by_elab emitInteger 1) = Value.integer (-3) := by
  simpInteger
  rw [Value.pow_integer _ _ _ (by decide), Value.intNeg_integer,
    Value.quotient_integer _ _ _ (by decide)]
  rfl

theorem parsed_remainder :
    eval policy valuation (by_elab emitInteger 2) = Value.integer 1 := by
  simpInteger
  rw [Value.modulo_integer _ _ _ (by decide)]
  rfl

theorem parsed_small_negative_quotient :
    eval policy valuation (by_elab emitInteger 3) = Value.integer (-1) := by
  simpInteger
  rw [Value.quotient_integer _ _ _ (by decide)]
  rfl

theorem parsed_prefix_precedence :
    eval policy valuation (by_elab emitInteger 16) = Value.integer (-2) := by
  simpInteger
  rw [Value.pow_integer _ _ _ (by decide), Value.quotient_integer _ _ _ (by decide),
    Value.intNeg_integer]
  rfl

theorem parsed_power :
    eval policy valuation (by_elab emitInteger 4) = Value.integer (-8) ∧
      eval policy valuation (by_elab emitInteger 5) = Value.integer 1 := by
  simpInteger
  rw [Value.pow_integer _ _ _ (by decide), Value.pow_integer _ _ _ (by decide)]
  exact ⟨rfl, rfl⟩

theorem parsed_product :
    eval policy valuation (by_elab emitInteger 17) = Value.integer (-6) := by
  simpInteger
  rfl

theorem parsed_guard (a d : Int)
    (ha : valuation.flexible (.declared ⟨root, [.unit 0, .member 0]⟩) = Value.integer a)
    (hd : valuation.flexible (.declared ⟨root, [.unit 0, .member 1]⟩) = Value.integer d) :
    eval policy valuation (by_elab emitInteger 6) = Value.integer (if 0 < d then a / d else 99) := by
  rw [eval_ite]
  simpInteger
  rw [ha, hd, guard_value]
  unfold selectBranch
  rw [ite_eq_left (Booleans.isBoolean_ofProp _ _)]
  have holds := Booleans.holds_ofProp policy.booleans (0 < d)
  by_cases h : 0 < d
  · rw [ite_eq_left (holds.mpr h), ite_eq_left h]
    exact Value.quotient_integer _ _ _ h
  · rw [ite_eq_right (fun hp => h (holds.mp hp)), ite_eq_right h]
    rfl

theorem parsed_divisor_policy :
    eval policy valuation (by_elab emitInteger 7) = policy.numeric .quotient [Value.integer 8, Value.integer 0] ∧
    eval policy valuation (by_elab emitInteger 8) = policy.numeric .quotient [Value.integer 8, Value.integer (-3)] ∧
    eval policy valuation (by_elab emitInteger 9) = policy.numeric .modulo [Value.integer 8, Value.integer 0] ∧
    eval policy valuation (by_elab emitInteger 10) = policy.numeric .modulo [Value.integer 8, Value.integer (-3)] := by
  simpInteger
  exact ⟨Value.quotient_nonpositive _ _ _ (by decide), Value.quotient_nonpositive _ _ _ (by decide),
    Value.modulo_nonpositive _ _ _ (by decide), Value.modulo_nonpositive _ _ _ (by decide)⟩

theorem parsed_ill_typed_policy :
    eval policy valuation (by_elab emitInteger 11) = policy.numeric .quotient [Value.boolean true, Value.integer 3] ∧
    eval policy valuation (by_elab emitInteger 12) = policy.numeric .modulo [Value.integer 8, Value.boolean false] ∧
    eval policy valuation (by_elab emitInteger 13) = policy.numeric .pow [Value.integer 2, Value.boolean true] := by
  simpInteger
  simp only [Policy.booleans]
  exact ⟨Value.quotient_bad_left _ (Value.asInt_boolean _),
    Value.modulo_bad_right _ (Value.asInt_boolean _), by simp [Value.pow]⟩

theorem parsed_power_policy :
    eval policy valuation (by_elab emitInteger 14) = policy.numeric .pow [Value.integer 2, Value.integer (-1)] ∧
    eval policy valuation (by_elab emitInteger 15) = policy.numeric .pow [Value.integer 0, Value.integer 0] := by
  simpInteger
  exact ⟨Value.pow_unspecified _ _ _ (by decide), Value.pow_unspecified _ _ _ (by decide)⟩

theorem parsed_lookalike :
    eval policy valuation (by_elab emitLookalike 3 1) = Value.integer 42 ∧
    eval policy valuation (by_elab emitLookalike 4 0) = Value.integer 19 ∧
    eval policy valuation (by_elab emitLookalike 5 2) = Value.integer 23 :=
  ⟨rfl, rfl, rfl⟩

open Lean in
run_cmd do
  let declarations := [``IntegerSource.lowerState, ``IntegerSource.external,
    ``Value.pow_integer, ``Value.quotient_modulo_iff, ``Value.modulo_mem_intRange,
    ``Value.modulo_eq_sub_mul_quotient,
    ``parsed_quotient, ``parsed_remainder, ``parsed_small_negative_quotient, ``parsed_prefix_precedence,
    ``parsed_power, ``parsed_product, ``parsed_guard,
    ``parsed_divisor_policy, ``parsed_ill_typed_policy, ``parsed_power_policy, ``parsed_lookalike]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  logInfo m!"Transitive axiom audit passed for {declarations.length} integer declarations"

end Silmaril.Logic.Temporal.TLA.SourceAcceptance.IntegerArithmetic
