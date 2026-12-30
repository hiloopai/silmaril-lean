module

public import Silmaril.Logic.Temporal.TLA.DataElab.RealSource.Thms
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Reals.Power.Thms
public import Lean
public meta import Lean
meta import Silmaril.Logic.Temporal.TLA.DataElab.RealSource.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs

namespace Silmaril.Logic.Temporal.TLA.SourceAcceptance.RealArithmetic

open DataElab DataElab.Tagged DataElab.RealSource Data.Tagged Resolution

private abbrev RealTerm := DataElab.Term RealSource.signature
private meta abbrev root : ModuleId := "fixture/RealArithmetic"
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
  parse (← IO.FS.readFile "tests/semantics/tla-real-source/RealArithmetic.tla")

private def requireReference (registry : CheckedRegistry) (path : Path) (expected : BindingId) :
    TermElabM Unit := do
  let checked ← checkedModule registry root
  unless checked.referenceAt path == some ⟨expected, .application⟩ do
    throwError "unexpected reference at {reprStr path}: {reprStr (checked.referenceAt path)}"

/-- Each ordered-field operator resolves to its originating Naturals or Integers declaration. -/
private def requireUses (registry : CheckedRegistry) (declaration : ModuleId → Nat → BindingId) :
    TermElabM Unit := do
  let naturals := declaration IntegerSource.naturalsId
  requireReference registry [.unit 2, .body] (naturals 1)
  requireReference registry [.unit 3, .body, .operand 0] (naturals 2)
  requireReference registry [.unit 4, .body, .operand 0] (declaration IntegerSource.integersId 1)
  requireReference registry [.unit 6, .body] (naturals 3)
  requireReference registry [.unit 8, .body] (naturals 5)
  requireReference registry [.unit 11, .body] (naturals 6)
  requireReference registry [.unit 10, .body] (naturals 7)
  requireReference registry [.unit 12, .body] (naturals 8)
  requireReference registry [.unit 19, .body] (naturals 4)
  requireReference registry [.unit 20, .body] (naturals 11)
  requireReference registry [.unit 21, .body, .operand 0] (naturals 4)
  requireReference registry [.unit 23, .body] (naturals 4)
  requireReference registry [.unit 29, .body] (naturals 4)
  requireReference registry [.unit 34, .body, .operand 0] (naturals 4)
  requireReference registry [.unit 36, .body] (naturals 4)
  requireReference registry [.unit 39, .body] (naturals 4)
  requireReference registry [.unit 40, .body, .operand 0] (naturals 11)
  requireReference registry [.unit 40, .body, .operand 1] (naturals 11)
  requireReference registry [.unit 41, .body, .operand 0] (naturals 11)
  requireReference registry [.unit 44, .body, .operand 1] (naturals 11)
  requireReference registry [.unit 47, .body] (naturals 11)

/-- The attested members that the real profile routes to real operations. -/
private def lifted : List (ModuleId × Nat × RealPrimitive) :=
  [(IntegerSource.naturalsId, 1, .add), (IntegerSource.naturalsId, 2, .sub),
    (IntegerSource.naturalsId, 3, .mul), (IntegerSource.naturalsId, 5, .lt),
    (IntegerSource.naturalsId, 6, .gt), (IntegerSource.naturalsId, 7, .le),
    (IntegerSource.naturalsId, 8, .ge), (IntegerSource.naturalsId, 4, .pow),
    (IntegerSource.naturalsId, 11, .interval), (IntegerSource.integersId, 1, .neg)]

-- Compare the complete resolved pinned modules with the signature projection,
-- and check the interpretation table at every attested identity.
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
  for (id, operators) in IntegerSource.members do
    let original ← checkedModule full id
    let view ← checkedModule projected id
    unless original.source.map (·.units.length) == some operators.length &&
        view.source.isNone && original.imports == view.imports &&
        original.exports.length == view.exports.length do
      throwError "unexpected source units, imports or exports for {id}"
    for ((name, op), index) in operators.zipIdx do
      let slots := List.replicate op.arity Slot.expression
      unless original.bindingAt name == some ⟨unitId id index, name.canonical, .operator, slots, false⟩ &&
          view.bindingAt name == some ⟨memberId id index, name.canonical, .operator, slots, false⟩ do
        throwError "unexpected declaration identity or shape for {reprStr name} in {id}"
      let expected : Operator := match lifted.find? (fun (m, i, _) => m == id && i == index) with
        | some (_, _, real) => .inr real
        | none => .inl op
      unless RealSource.operatorAt (memberId id index) == some expected &&
          IntegerSource.operatorAt (memberId id index) == some op &&
          (RealSource.operatorAt (unitId id index)).isNone do
        throwError "unexpected interpretation for {reprStr name} in {id}"
  unless lifted.all fun (id, index, _) => (IntegerSource.members.lookup id).any (index < ·.length) do
    throwError "lifted member outside the attested signatures"
  requireUses full unitId
  requireUses projected memberId
  let levels ← ofExcept ((Levels.check projected (RealSource.levels projected)).mapError reprStr)
  for index in List.range 49 do
    unless (levels.operatorAt (unitId root index)).map (·.result.floor) == some .constant do
      throwError "unexpected level for unit {index}"
  logInfo "Pinned declarations, real interpretation table, resolver uses and constant levels checked"

-- A same-named Naturals signature under a foreign ID lacks an interpretation.
run_cmd Elab.Command.liftTermElabM do
  let source ← parse r"
---- MODULE ForeignClient ----
EXTENDS Naturals
Sum == 1 + 2
Power == 2 ^ 3
Range == 1 .. 2
====
"
  let foreignId : ModuleId := "foreign/Naturals"
  let some naturals := RealSource.inputs.lookup IntegerSource.naturalsId
    | throwError "missing Naturals signature"
  let registry ← resolveGraph source [("Naturals", foreignId)] [(foreignId, naturals)]
  let id := memberId foreignId 1
  requireReference registry [.unit 0, .body] id
  match RealSource.lowerState registry 32 (unitId root 0) with
  | .error (.levels ⟨⟨home, _⟩, .missingExternalSignature _⟩) =>
    unless home == foreignId do throwError "wrong level diagnostic"
  | result => throwError "expected foreign levels to be rejected, got {reprStr (result.map (fun _ => ()))}"
  match lowerDefinition registry RealSource.signature 32 (unitId root 0) with
  | .error ⟨⟨home, path⟩, .missingPrimitive rejected⟩ =>
    unless home == root && path == [.unit 0, .body] && rejected == id do
      throwError "wrong missing-primitive diagnostic"
  | result => throwError "expected an unadmitted foreign declaration, got {reprStr (result.map (·.term))}"
  let pow := memberId foreignId 4
  requireReference registry [.unit 1, .body] pow
  match lowerDefinition registry RealSource.signature 32 (unitId root 1) with
  | .error ⟨⟨home, path⟩, .missingPrimitive rejected⟩ =>
    unless home == root && path == [.unit 1, .body] && rejected == pow do
      throwError "wrong missing-primitive diagnostic for ^"
  | result => throwError "expected an unadmitted foreign ^, got {reprStr (result.map (·.term))}"
  let range := memberId foreignId 11
  requireReference registry [.unit 2, .body] range
  match lowerDefinition registry RealSource.signature 32 (unitId root 2) with
  | .error ⟨⟨home, path⟩, .missingPrimitive rejected⟩ =>
    unless home == root && path == [.unit 2, .body] && rejected == range do
      throwError "wrong missing-primitive diagnostic for .."
  | result => throwError "expected an unadmitted foreign .., got {reprStr (result.map (·.term))}"
  logInfo "Foreign same-named +, ^ and .. rejected by levels and at their exact call sites"

-- The integer profile keeps rejecting real operands written as decimals.
run_cmd Elab.Command.liftTermElabM do
  let source ← parse r"
---- MODULE IntegerOnly ----
EXTENDS Integers
MixedSum == 0.5 + 1
RealPower == 0.5 ^ 2
IntegerReciprocal == 2 ^ (-1)
FractionalInterval == 0.5 .. 2
====
"
  let registry ← resolveGraph source [("Integers", IntegerSource.integersId)] IntegerSource.inputs
  for index in [0, 1, 3] do
    match IntegerSource.lowerState registry 32 (unitId root index) with
    | .error (.lowering ⟨⟨home, path⟩, .unsupported .literal⟩) =>
      unless home == root && path == [.unit index, .body, .operand 0] do
        throwError "wrong literal diagnostic site"
    | _ => throwError "expected the integer profile to reject a decimal operand"
  -- A negative integer exponent lowers to the same attested `^`, whose integer
  -- interpretation keeps the fixed policy (`parsed_integer_profile_negative`).
  requireReference registry [.unit 2, .body] (memberId IntegerSource.naturalsId 4)
  match IntegerSource.lowerState registry 32 (unitId root 2) with
  | .ok checked =>
    let .external id _ _ [.numeral 2, .external neg _ _ [.numeral 1]] := checked.term
      | throwError "unexpected integer-profile term"
    unless id == memberId IntegerSource.naturalsId 4 && neg == memberId IntegerSource.integersId 1 do
      throwError "unexpected integer-profile identities"
    unless IntegerSource.operatorAt id == some .pow do throwError "integer ^ not routed to pow"
  | .error e => throwError "expected the integer profile to lower 2 ^ (-1): {reprStr e}"
  logInfo "Integer profile rejects a decimal operand of +, ^ and .. and lowers 2 ^ (-1) to its ^"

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
  | .enum values =>
    let values ← Meta.mkListLit (mkApp2 (mkConst ``DataElab.Term) sig core) (← values.mapM quoteTerm)
    return node ``DataElab.Term.enum #[values]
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
  let registry ← resolveGraph (← fixture) realImports RealSource.inputs
  quoteTerm (← ofExcept ((RealSource.lowerState registry 32 (unitId root index)).mapError reprStr)).term

private def lookalike : TermElabM Surface.Module := parse r"
---- MODULE Lookalike ----
a + b == 42
a < b == FALSE
Sum == 0.5 + 0.5
Less == 0.5 < 1
a ^ b == 42
Power == 0.5 ^ 2
a .. b == 42
Range == 0.5 .. 2
====
"

/-- Local operators expand their own bodies, never the standard interpretation. -/
private def emitLookalike (index declaration : Nat) : TermElabM Lean.Expr := do
  let registry ← resolveGraph (← lookalike) [] []
  let id := unitId root declaration
  requireReference registry [.unit index, .body] id
  unless RealSource.operatorAt id == none do throwError "local body received a standard interpretation"
  quoteTerm (← ofExcept ((RealSource.lowerState registry 32 (unitId root index)).mapError reprStr)).term

end

private noncomputable def eval (policy : Policy.{0}) (valuation : Valuation Value.{0})
    (term : RealTerm) : Value.{0} :=
  term.eval policy.operations policy.booleans (external policy) valuation (fun _ => Value.set .empty)

private theorem integer_nat (n : Nat) : Value.integer.{0} (Int.ofNat n) = Value.real (n : ℝ) := by
  rw [← Value.real_intCast]
  simp

private theorem ofProp_of {p : Prop} (h : p) : Value.ofProp.{0} p = Value.boolean true := by
  simp [Value.ofProp, h]

private theorem ofProp_of_not {p : Prop} (h : ¬ p) : Value.ofProp.{0} p = Value.boolean false := by
  simp [Value.ofProp, h]

variable (policy : Policy.{0}) (valuation : Valuation Value.{0})

-- Prove the fixed `operatorAt` lookups once. Passing `rfl` directly to the
-- rewrite rules makes every `simpReal` reduce the same table again.
private theorem op_div : operatorAt (memberId realsId 1) = some (.inr .div) := rfl
private theorem op_add : operatorAt (memberId IntegerSource.naturalsId 1) = some (.inr .add) := rfl
private theorem op_sub : operatorAt (memberId IntegerSource.naturalsId 2) = some (.inr .sub) := rfl
private theorem op_mul : operatorAt (memberId IntegerSource.naturalsId 3) = some (.inr .mul) := rfl
private theorem op_lt : operatorAt (memberId IntegerSource.naturalsId 5) = some (.inr .lt) := rfl
private theorem op_gt : operatorAt (memberId IntegerSource.naturalsId 6) = some (.inr .gt) := rfl
private theorem op_le : operatorAt (memberId IntegerSource.naturalsId 7) = some (.inr .le) := rfl
private theorem op_ge : operatorAt (memberId IntegerSource.naturalsId 8) = some (.inr .ge) := rfl
private theorem op_neg : operatorAt (memberId IntegerSource.integersId 1) = some (.inr .neg) := rfl
private theorem op_integers :
    operatorAt (memberId IntegerSource.integersId 0) = some (.inl .integers) := rfl
private theorem op_pow : operatorAt (memberId IntegerSource.naturalsId 4) = some (.inr .pow) := rfl
private theorem op_interval :
    operatorAt (memberId IntegerSource.naturalsId 11) = some (.inr .interval) := rfl

/-- Unfold the lowered term to the tagged real operations on real numerals. -/
macro "simpReal" : tactic =>
  `(tactic| simp (disch := norm_num) only [eval, DataElab.Term.eval, DataElab.Term.evalList,
    Policy.numeral_eq, Bool.false_eq_true, ite_false, Policy.ofProp_eq, Policy.mem_value,
    external_real_apply _ op_div, external_real_apply _ op_add,
    external_real_apply _ op_sub, external_real_apply _ op_mul,
    external_real_apply _ op_lt, external_real_apply _ op_gt,
    external_real_apply _ op_le, external_real_apply _ op_ge,
    external_real_apply _ op_neg, external_integer_apply _ op_integers,
    external_real_apply _ op_pow, external_real_apply _ op_interval,
    div_apply, add_apply, sub_apply, mul_apply, neg_apply, le_apply, ge_apply, lt_apply,
    gt_apply, pow_apply, interval_apply, Policy.integers_apply, integer_nat,
    Value.realInterval_real,
    Value.div_real, Value.realAdd_real, Value.realSub_real, Value.realMul_real,
    Value.realNeg_real, Value.extendedLe_real, Value.extendedLt_real, Value.real_injective.eq_iff,
    Nat.cast_ofNat])

/-- Non-integral operands: `1.5 + 2.25 = 3.75`. -/
theorem parsed_sum : eval policy valuation (by_elab emitReal 0) = Value.boolean true := by
  simpReal
  exact ofProp_of (by norm_num)

/-- A mixed sum: `0.5 + 1 = 1.5`. -/
theorem parsed_mixed_sum : eval policy valuation (by_elab emitReal 1) = Value.boolean true := by
  simpReal
  exact ofProp_of (by norm_num)

/-- An integral real sum is the tagged integer: `0.5 + 0.5` is `1`. -/
theorem parsed_integral_sum : eval policy valuation (by_elab emitReal 2) = Value.integer 1 := by
  simpReal
  rw [← Value.real_intCast]
  norm_num

theorem parsed_difference : eval policy valuation (by_elab emitReal 3) = Value.boolean true := by
  simpReal
  exact ofProp_of (by norm_num)

/-- `-. a == 0 - a` holds on a non-integral real. -/
theorem parsed_negation : eval policy valuation (by_elab emitReal 4) = Value.boolean true := by
  simpReal
  exact ofProp_of (by norm_num)

theorem parsed_product : eval policy valuation (by_elab emitReal 5) = Value.boolean true := by
  simpReal
  exact ofProp_of (by norm_num)

theorem parsed_mixed_product : eval policy valuation (by_elab emitReal 6) = Value.real (3 / 2) := by
  simpReal
  norm_num

/-- Integer conservativity on a parsed integer expression: `2 + 3 * 4 - 1` is `13`. -/
theorem parsed_integer_arithmetic :
    eval policy valuation (by_elab emitReal 7) = Value.integer 13 := by
  simpReal
  rw [← Value.real_intCast]
  norm_num

theorem parsed_order :
    eval policy valuation (by_elab emitReal 8) = Value.boolean true ∧
      eval policy valuation (by_elab emitReal 9) = Value.boolean false ∧
      eval policy valuation (by_elab emitReal 10) = Value.boolean true ∧
      eval policy valuation (by_elab emitReal 11) = Value.boolean true ∧
      eval policy valuation (by_elab emitReal 12) = Value.boolean false ∧
      eval policy valuation (by_elab emitReal 13) = Value.boolean true := by
  simpReal
  exact ⟨ofProp_of (by norm_num), ofProp_of_not (by norm_num), ofProp_of (by norm_num),
    ofProp_of (by norm_num), ofProp_of_not (by norm_num), ofProp_of (by norm_num)⟩

/-- `0.5 + 0.5 \in Int`: the integral sum is a member of `Int`. -/
theorem parsed_sum_in_int : eval policy valuation (by_elab emitReal 14) = Value.boolean true := by
  simpReal
  rw [show (5 / 10 + 5 / 10 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, Value.real_intCast, Value.mem_set,
    SetData.mem_integers]
  exact ofProp_of ⟨1, rfl⟩

private theorem half_not_integral : ∀ n : ℤ, (n : ℝ) ≠ 5 / 10 := by
  intro n h
  have h2 : (2 * n : ℝ) = 1 := by rw [h]; norm_num
  have : (2 * n : ℤ) = 1 := by exact_mod_cast h2
  omega

/-- Wrong-kind operands reach the integer profile's fixed policy calls, with
the original operands. Neither operand of `{} \leq 0.5` is `Infinity`, so the
extended order keeps the `.le` policy. -/
theorem parsed_malformed :
    eval policy valuation (by_elab emitReal 15) =
        policy.numeric .add [Value.boolean true, Value.real (5 / 10)] ∧
      eval policy valuation (by_elab emitReal 16) =
        policy.numeric .intNeg [Value.set (SetData.enum [])] ∧
      eval policy valuation (by_elab emitReal 17) =
        policy.numeric .le [Value.set (SetData.enum []), Value.real (5 / 10)] ∧
      eval policy valuation (by_elab emitReal 18) = Value.boolean true := by
  simpReal
  refine ⟨Value.realAdd_bad_left _ (Value.asReal_boolean _),
    Value.realNeg_bad _ (Value.asReal_set _),
    Value.extendedLe_bad _ (.inl (Value.asReal_set _)) (Value.real_ne_set _ _).symm
      (fun h => absurd h (Value.set_ne_infinity _)) (fun h => absurd h (Value.real_ne_infinity _)),
    Value.extendedLe_self _ _⟩

private theorem real_int (n : ℤ) (r : ℝ) (h : (n : ℝ) = r) : Value.real.{0} r = Value.integer n := by
  rw [← h, Value.real_intCast]

/-- A parsed natural exponent arrives as the real numeral `n`. -/
private theorem realPow_real (p : Unspecified.{0}) (a b : ℝ) (n : ℕ) (hb : (n : ℝ) = b)
    (h : a ≠ 0 ∨ n ≠ 0) : Value.realPow p (Value.real a) (Value.real b) = Value.real (a ^ n) := by
  rw [real_int n b (by rw [← hb]; norm_cast), Value.realPow_real_natCast p a n h]

/-- `a .. b` on real bounds is the integer interval `⌈a⌉ .. ⌊b⌋`. -/
private theorem range_eq (a b : ℝ) (lo hi : ℤ) (hlo : ⌈a⌉ = lo) (hhi : ⌊b⌋ = hi) :
    Value.set.{0} (SetData.realRange a b) = Value.set (SetData.intRange lo hi) := by
  rw [SetData.realRange_eq_intRange, hlo, hhi]

/-- `a .. b` is empty when `⌊b⌋ < ⌈a⌉`. -/
private theorem range_empty (a b : ℝ) (lo hi : ℤ) (hlo : ⌈a⌉ = lo) (hhi : ⌊b⌋ = hi) (h : hi < lo) :
    Value.set.{0} (SetData.realRange a b) = Value.set (SetData.enum []) :=
  congrArg Value.set ((SetData.realRange_eq_empty_iff a b).mpr (hlo ▸ hhi ▸ h))

/-- A non-integral base takes exact natural powers: `0.5 ^ 2` is `real (1/4)`.
`0.5 .. 2` is the set of integers `1 .. 2`. -/
theorem parsed_power_and_interval :
    eval policy valuation (by_elab emitReal 19) = Value.real (1 / 4) ∧
      eval policy valuation (by_elab emitReal 20) = Value.set (SetData.intRange 1 2) := by
  simpReal
  refine ⟨?_, ?_⟩
  · rw [realPow_real _ _ _ 2 (by norm_num) (by norm_num)]
    norm_num
  · exact range_eq _ _ 1 2 (Int.ceil_eq_iff.mpr (by norm_num)) (Int.floor_eq_iff.mpr (by norm_num))

/-- Real bounds: `0.5 .. 2.5 = 1 .. 2` (positive fractional bounds) and
`-1.5 .. 0.5 = -1 .. 0` (a negative fractional bound). Both sides use the
attested `..`. `1.0 .. 3.0 = 1 .. 3`: integral decimals are the tagged integers. -/
theorem parsed_interval_bounds :
    eval policy valuation (by_elab emitReal 40) = Value.boolean true ∧
      eval policy valuation (by_elab emitReal 41) = Value.boolean true ∧
      eval policy valuation (by_elab emitReal 46) = Value.boolean true := by
  simpReal
  refine ⟨?_, ?_, ?_⟩
  · rw [range_eq _ _ 1 2 (Int.ceil_eq_iff.mpr (by norm_num)) (Int.floor_eq_iff.mpr (by norm_num)),
      range_eq _ _ 1 2 (Int.ceil_eq_iff.mpr (by norm_num)) (Int.floor_eq_iff.mpr (by norm_num))]
    exact ofProp_of rfl
  · rw [range_eq _ _ (-1) 0 (Int.ceil_eq_iff.mpr (by norm_num)) (Int.floor_eq_iff.mpr (by norm_num)),
      range_eq _ _ (-1) 0 (Int.ceil_eq_iff.mpr (by norm_num)) (Int.floor_eq_iff.mpr (by norm_num))]
    exact ofProp_of rfl
  · rw [range_eq _ _ 1 3 (Int.ceil_eq_iff.mpr (by norm_num)) (Int.floor_eq_iff.mpr (by norm_num)),
      range_eq _ _ 1 3 (Int.ceil_eq_iff.mpr (by norm_num)) (Int.floor_eq_iff.mpr (by norm_num))]
    exact ofProp_of rfl

/-- Empty ranges: `0.25 .. 0.75 = {}` although `0.25 ≤ 0.75`, since no integer
lies between the bounds, and `2 .. 1.5 = {}`. -/
theorem parsed_interval_empty :
    eval policy valuation (by_elab emitReal 42) = Value.boolean true ∧
      eval policy valuation (by_elab emitReal 43) = Value.boolean true := by
  simpReal
  refine ⟨?_, ?_⟩
  · rw [range_empty _ _ 1 0 (Int.ceil_eq_iff.mpr (by norm_num)) (Int.floor_eq_iff.mpr (by norm_num))
      (by decide)]
    exact ofProp_of rfl
  · rw [range_empty _ _ 2 1 (Int.ceil_eq_iff.mpr (by norm_num)) (Int.floor_eq_iff.mpr (by norm_num))
      (by decide)]
    exact ofProp_of rfl

/-- Membership: `1 \in 0.5 .. 1.5` holds, and `0.5 \in 0 .. 1.5` does not, since
the range contains integers only. -/
theorem parsed_interval_member :
    eval policy valuation (by_elab emitReal 44) = Value.boolean true ∧
      eval policy valuation (by_elab emitReal 45) = Value.boolean false := by
  simpReal
  refine ⟨?_, ?_⟩
  · rw [real_int 1 _ (by norm_num), Value.mem_set, SetData.integer_mem_realRange]
    exact ofProp_of (by norm_num)
  · rw [Value.mem_set]
    exact ofProp_of_not (SetData.real_not_mem_realRange half_not_integral _ _)

/-- A bound that is not a real keeps the integer `..` policy on the original
operands: `TRUE .. 2.5` and `0.5 .. {}`. -/
theorem parsed_interval_policy :
    eval policy valuation (by_elab emitReal 47) =
        policy.numeric .interval [Value.boolean true, Value.real (25 / 10)] ∧
      eval policy valuation (by_elab emitReal 48) =
        policy.numeric .interval [Value.real (5 / 10), Value.set (SetData.enum [])] := by
  simpReal
  exact ⟨Value.realInterval_bad_left _ (Value.asReal_boolean _),
    Value.realInterval_bad_right _ (Value.asReal_set _)⟩

/-- The integer-only profile is unchanged at the attested `..`: `0.5 .. 2`
keeps its fixed policy call there, while the real profile returns `1 .. 2`. -/
theorem parsed_integer_profile_interval :
    (IntegerSource.external policy (memberId IntegerSource.naturalsId 11) 2 (by decide)).apply
        [Value.real (1 / 2), Value.integer 2] =
      policy.numeric .interval [Value.real (1 / 2), Value.integer 2] ∧
    (RealSource.external policy (memberId IntegerSource.naturalsId 11) 2 (by decide)).apply
        [Value.real (1 / 2), Value.integer 2] = Value.set (SetData.intRange 1 2) := by
  refine ⟨integer_external_interval_not_integral policy rfl _
    (fun n h => half_not_integral n (by rw [h]; norm_num)) _, ?_⟩
  rw [← Value.real_intCast 2, external_interval_real policy rfl _]
  exact range_eq _ _ 1 2 (Int.ceil_eq_iff.mpr (by norm_num)) (Int.floor_eq_iff.mpr (by norm_num))

/-- Exact results: `1.5 ^ 3 = 3.375`, `0.5 ^ 2.0 = 0.25` and
`(-0.5) ^ 3 = -0.125`. A decimal exponent with zero fraction is the natural `2`. -/
theorem parsed_power_exact :
    eval policy valuation (by_elab emitReal 21) = Value.boolean true ∧
      eval policy valuation (by_elab emitReal 25) = Value.boolean true ∧
      eval policy valuation (by_elab emitReal 33) = Value.boolean true := by
  simpReal
  refine ⟨?_, ?_, ?_⟩
  · rw [realPow_real _ _ _ 3 (by norm_num) (by norm_num)]
    exact ofProp_of (by norm_num)
  · rw [realPow_real _ _ _ 2 (by norm_num) (by norm_num)]
    exact ofProp_of (by norm_num)
  · rw [realPow_real _ _ _ 3 (by norm_num) (by norm_num)]
    exact ofProp_of (by norm_num)

/-- Integer coherence: integral real results are tagged integers, and integer
operands give the integer profile's powers. `0.5 ^ 2 * 4` is `1`, `2 ^ 10` is
`1024` and `2.0 ^ 3` is `8`. -/
theorem parsed_power_integral :
    eval policy valuation (by_elab emitReal 22) = Value.integer 1 ∧
      eval policy valuation (by_elab emitReal 23) = Value.integer 1024 ∧
      eval policy valuation (by_elab emitReal 24) = Value.integer 8 := by
  simpReal
  refine ⟨?_, ?_, ?_⟩
  · rw [realPow_real _ _ _ 2 (by norm_num) (by norm_num), Value.realMul_real]
    exact real_int 1 _ (by norm_num)
  · rw [realPow_real _ _ _ 10 (by norm_num) (by norm_num)]
    exact real_int 1024 _ (by norm_num)
  · rw [realPow_real _ _ _ 3 (by norm_num) (by norm_num)]
    exact real_int 8 _ (by norm_num)

/-- Zero exponent and zero base: `0.5 ^ 0` is `1` and `0.0 ^ 3` is `0`. -/
theorem parsed_power_zero :
    eval policy valuation (by_elab emitReal 26) = Value.integer 1 ∧
      eval policy valuation (by_elab emitReal 27) = Value.integer 0 := by
  simpReal
  refine ⟨?_, ?_⟩
  · rw [real_int 0 ((0 : ℕ) : ℝ) (by norm_num), Value.realPow_real_zero _ (by norm_num)]
  · rw [realPow_real _ _ _ 3 (by norm_num) (by norm_num)]
    exact real_int 0 _ (by norm_num)

/-- A parsed integer exponent arrives as the real numeral `n`. -/
private theorem realPow_real_int (p : Unspecified.{0}) (a b : ℝ) (n : ℤ) (hb : (n : ℝ) = b)
    (h : a ≠ 0) : Value.realPow p (Value.real a) (Value.real b) = Value.real (a ^ n) := by
  rw [real_int n b hb, Value.realPow_real_intCast p a n (.inl h)]

/-- Negative integer exponents of a nonzero base take Mathlib's integer power,
the reciprocal of a natural power: `2.5 ^ (-2) = 0.16` (non-integral base),
`(-2) ^ (-3) = -0.125` (negative base) and `2 ^ (-1)` is `real (1/2)`
(integer base, where the integer profile calls the policy). `0.5 ^ (-1)` is
the integer `2` and `(-0.5) ^ (-3)` is the integer `-8`. -/
theorem parsed_power_negative :
    eval policy valuation (by_elab emitReal 34) = Value.boolean true ∧
      eval policy valuation (by_elab emitReal 35) = Value.boolean true ∧
      eval policy valuation (by_elab emitReal 39) = Value.real (1 / 2) ∧
      eval policy valuation (by_elab emitReal 29) = Value.integer 2 ∧
      eval policy valuation (by_elab emitReal 36) = Value.integer (-8) := by
  simpReal
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [realPow_real_int _ _ _ (-2) (by norm_num) (by norm_num)]
    exact ofProp_of (by norm_num)
  · rw [realPow_real_int _ _ _ (-3) (by norm_num) (by norm_num)]
    exact ofProp_of (by norm_num)
  · rw [realPow_real_int _ _ _ (-1) (by norm_num) (by norm_num)]
    norm_num
  · rw [realPow_real_int _ _ _ (-1) (by norm_num) (by norm_num)]
    exact real_int 2 _ (by norm_num)
  · rw [realPow_real_int _ _ _ (-3) (by norm_num) (by norm_num)]
    exact real_int (-8) _ (by norm_num)

/-- Out-of-domain and deferred exponents reach the integer power's fixed policy
on the original operands: `0.0 ^ 0` and `0.0 ^ (-2)` (outside the reference
domain), `4 ^ 0.5`, `0 ^ 0.5` and `4 ^ (-0.5)` (non-integral exponent) and
`TRUE ^ 2` (non-real base). -/
theorem parsed_power_policy :
    eval policy valuation (by_elab emitReal 28) =
        policy.numeric .pow [Value.integer 0, Value.integer 0] ∧
      eval policy valuation (by_elab emitReal 37) =
        policy.numeric .pow [Value.integer 0, Value.integer (-2)] ∧
      eval policy valuation (by_elab emitReal 30) =
        policy.numeric .pow [Value.integer 4, Value.real (5 / 10)] ∧
      eval policy valuation (by_elab emitReal 31) =
        policy.numeric .pow [Value.integer 0, Value.real (5 / 10)] ∧
      eval policy valuation (by_elab emitReal 38) =
        policy.numeric .pow [Value.integer 4, Value.real (-(5 / 10))] ∧
      eval policy valuation (by_elab emitReal 32) =
        policy.numeric .pow [Value.boolean true, Value.integer 2] := by
  simpReal
  have h := Value.asInt_real_of_not_integral.{0} half_not_integral
  have h' : (Value.real.{0} (-(5 / 10))).asInt = none :=
    Value.asInt_real_of_not_integral fun n hn => half_not_integral (-n) (by push_cast; linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [real_int 0 _ (by norm_num), real_int 0 (0 : ℕ) (by norm_num), Value.realPow_zero_zero]
  · rw [real_int 0 _ (by norm_num), real_int (-2) _ (by norm_num), Value.realPow_zero_neg _ (by norm_num)]
  · rw [real_int 4 _ (by norm_num), Value.realPow_bad_right _ h]
  · rw [real_int 0 _ (by norm_num), Value.realPow_bad_right _ h]
  · rw [real_int 4 _ (by norm_num), Value.realPow_bad_right _ h']
  · rw [real_int 2 2 (by norm_num)]
    exact Value.realPow_bad_left (x := Value.boolean true) _ (Value.asReal_boolean _)

/-- The integer-only profile is unchanged at the attested `^`: `2 ^ (-1)`
keeps its fixed policy call there, while the real profile returns `1/2`. -/
theorem parsed_integer_profile_negative :
    (IntegerSource.external policy (memberId IntegerSource.naturalsId 4) 2 (by decide)).apply
        [Value.integer 2, Value.integer (-1)] =
      policy.numeric .pow [Value.integer 2, Value.integer (-1)] ∧
    (RealSource.external policy (memberId IntegerSource.naturalsId 4) 2 (by decide)).apply
        [Value.integer 2, Value.integer (-1)] = Value.real (1 / 2) := by
  refine ⟨integer_external_pow_neg policy rfl _ _ (by norm_num), ?_⟩
  rw [← Value.real_intCast 2, external_pow_nonzero policy rfl _ (by norm_num) (-1)]
  norm_num

/-- Local `+`, `<`, `^` and `..` expand their own bodies, not the standard interpretation. -/
theorem parsed_lookalike :
    eval policy valuation (by_elab emitLookalike 2 0) = Value.integer 42 ∧
      eval policy valuation (by_elab emitLookalike 3 1) = Value.boolean false ∧
      eval policy valuation (by_elab emitLookalike 5 4) = Value.integer 42 ∧
      eval policy valuation (by_elab emitLookalike 7 6) = Value.integer 42 :=
  ⟨rfl, rfl, rfl, rfl⟩

open Lean in
run_cmd do
  let declarations := [``RealSource.lowerState, ``RealSource.external,
    ``RealSource.external_conservative, ``RealSource.operatorAt_of_integer,
    ``Value.realAdd_real, ``Value.realSub_real, ``Value.realMul_real, ``Value.realNeg_real,
    ``Value.realLe_real, ``Value.realLt_real, ``Value.realAdd_real_integer,
    ``Value.realMul_integer_real, ``Value.realLt_integer_real, ``Value.realLe_real_integer,
    ``Value.realAdd_eq_add, ``Value.realSub_eq_sub, ``Value.realMul_eq_mul,
    ``Value.realLe_eq_le, ``Value.realLt_eq_lt, ``Value.realNeg_eq_intNeg,
    ``Value.realAdd_integer, ``Value.realSub_integer, ``Value.realMul_integer,
    ``Value.realNeg_integer, ``Value.realLe_integer, ``Value.realLt_integer,
    ``Value.realLe_self, ``Value.extendedLe_real, ``Value.extendedLt_real,
    ``Value.extendedLe_self, ``Value.extendedLe_bad, ``Value.realAdd_bad_left, ``Value.realAdd_bad_right,
    ``Value.realLe_bad_left, ``Value.realNeg_bad,
    ``parsed_sum, ``parsed_mixed_sum, ``parsed_integral_sum, ``parsed_difference,
    ``parsed_negation, ``parsed_product, ``parsed_mixed_product, ``parsed_integer_arithmetic,
    ``Value.realPow_real_natCast, ``Value.realPow_real_zero, ``Value.realPow_real_one,
    ``Value.realPow_zero_natCast, ``Value.realPow_zero_zero, ``Value.realPow_succ,
    ``Value.realPow_eq_pow, ``Value.realPow_integer, ``Value.realPow_zero_neg,
    ``Value.realPow_real_intCast, ``Value.realPow_real_neg_natCast, ``Value.realPow_neg,
    ``Value.realPow_integer_neg, ``Value.realPow_intCast_eq_of_one_add_zero,
    ``Value.realPow_eq_of_powAlgebra, ``Value.realPow_intCast_eq_rpow,
    ``ProtoReals.intPow_of_one_add, ``ProtoReals.intPow_of_one_add_zero,
    ``ProtoReals.PowAlgebra.intPow, ``ProtoReals.powDomain_intCast,
    ``RealSource.external_pow_nonzero, ``RealSource.integer_external_pow_neg,
    ``Value.realPow_bad_left, ``Value.realPow_bad_right, ``Value.realPow_eq_of_one_add_zero,
    ``Value.realPow_eq_rpow, ``ProtoReals.not_powMonotone,
    ``ProtoReals.not_exists_powAlgebra_powMonotone, ``ProtoReals.powAlgebra_rpow,
    ``ProtoReals.natPow_of_one_add_zero, ``ProtoReals.PowAlgebra.natPow,
    ``ProtoReals.powDomain_natCast, ``ProtoReals.not_powDomain_zero,
    ``parsed_order, ``parsed_sum_in_int, ``parsed_malformed, ``parsed_power_and_interval,
    ``parsed_power_exact, ``parsed_power_integral, ``parsed_power_zero, ``parsed_power_policy,
    ``parsed_power_negative, ``parsed_integer_profile_negative,
    ``SetData.mem_realRange, ``SetData.integer_mem_realRange, ``SetData.real_not_mem_realRange,
    ``SetData.realRange_eq_intRange, ``SetData.realRange_intCast, ``SetData.realRange_eq_empty_iff,
    ``Value.realInterval_real, ``Value.realInterval_real_integer, ``Value.realInterval_integer_real,
    ``Value.mem_realInterval_iff_realLe, ``Value.realInterval_eq_interval,
    ``Value.realInterval_integer, ``Value.realInterval_not_integral_left,
    ``Value.realInterval_not_integral_right, ``Value.realInterval_bad_left,
    ``Value.realInterval_bad_right, ``RealSource.external_interval_real,
    ``RealSource.integer_external_interval_not_integral, ``parsed_interval_bounds,
    ``parsed_interval_empty, ``parsed_interval_member, ``parsed_interval_policy,
    ``parsed_integer_profile_interval, ``parsed_lookalike]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  logInfo m!"Transitive axiom audit passed for {declarations.length} real arithmetic declarations"

end Silmaril.Logic.Temporal.TLA.SourceAcceptance.RealArithmetic
