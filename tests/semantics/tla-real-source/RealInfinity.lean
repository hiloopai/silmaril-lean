module

public import Silmaril.Logic.Temporal.TLA.DataElab.RealSource.Thms
public import Lean
public meta import Lean
meta import Silmaril.Logic.Temporal.TLA.DataElab.RealSource.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs

namespace Silmaril.Logic.Temporal.TLA.SourceAcceptance.RealInfinity

open DataElab DataElab.Tagged DataElab.RealSource Data.Tagged Resolution

private abbrev RealTerm := DataElab.Term RealSource.signature
private meta abbrev root : ModuleId := "fixture/RealInfinity"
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
  parse (← IO.FS.readFile "tests/semantics/tla-real-source/RealInfinity.tla")

private def requireReference (registry : CheckedRegistry) (path : Path) (expected : BindingId) :
    TermElabM Unit := do
  let checked ← checkedModule registry root
  unless checked.referenceAt path == some ⟨expected, .application⟩ do
    throwError "unexpected reference at {reprStr path}: {reprStr (checked.referenceAt path)}"

/-- `Infinity` and each order operator resolve to their originating declarations. -/
private def requireUses (registry : CheckedRegistry) (declaration : ModuleId → Nat → BindingId) :
    TermElabM Unit := do
  let naturals := declaration IntegerSource.naturalsId
  let reals := declaration realsId
  requireReference registry [.unit 0, .body] (reals 2)
  requireReference registry [.unit 1, .body, .operand 0] (reals 2)
  requireReference registry [.unit 1, .body, .operand 1] (reals 0)
  requireReference registry [.unit 6, .body] (naturals 5)
  requireReference registry [.unit 6, .body, .operand 1] (reals 2)
  requireReference registry [.unit 7, .body] (naturals 7)
  requireReference registry [.unit 8, .body] (naturals 6)
  requireReference registry [.unit 8, .body, .operand 0] (reals 2)
  requireReference registry [.unit 9, .body] (naturals 8)
  requireReference registry [.unit 23, .body] (declaration IntegerSource.integersId 1)
  requireReference registry [.unit 25, .body] (naturals 11)
  requireReference registry [.unit 26, .body] (reals 1)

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
  let original ← checkedModule full realsId
  let view ← checkedModule projected realsId
  let name : Resolution.Name := .ident "Infinity"
  unless original.bindingAt name == some ⟨unitId realsId 2, name.canonical, .operator, [], false⟩ &&
      view.bindingAt name == some ⟨memberId realsId 2, name.canonical, .operator, [], false⟩ do
    throwError "unexpected Infinity identity"
  unless RealSource.operatorAt (memberId realsId 2) == some (.inr .infinity) &&
      (RealSource.operatorAt (unitId realsId 2)).isNone && infinityId == memberId realsId 2 do
    throwError "unexpected Infinity interpretation"
  for (index, op) in [(5, RealPrimitive.lt), (6, .gt), (7, .le), (8, .ge)] do
    unless RealSource.operatorAt (memberId IntegerSource.naturalsId index) == some (.inr op) do
      throwError "order member {index} not routed to the extended order"
  requireUses full unitId
  requireUses projected memberId
  let levels ← ofExcept ((Levels.check projected (RealSource.levels projected)).mapError reprStr)
  for index in List.range 27 do
    unless (levels.operatorAt (unitId root index)).map (·.result.floor) == some .constant do
      throwError "unexpected level for unit {index}"
  logInfo "Pinned Infinity identity, order routing, resolver uses and constant levels checked"

-- A same-named Reals signature under a foreign ID has no interpretation.
run_cmd Elab.Command.liftTermElabM do
  let source ← parse r"
---- MODULE ForeignClient ----
EXTENDS Reals
Uses == Infinity
Order == 1 < Infinity
====
"
  let foreignId : ModuleId := "foreign/Reals"
  let some signature := RealSource.inputs.lookup realsId | throwError "missing Reals signature"
  let registry ← resolveGraph source [("Reals", foreignId)] ((foreignId, signature) :: IntegerSource.inputs)
  let id := memberId foreignId 2
  requireReference registry [.unit 0, .body] id
  requireReference registry [.unit 1, .body] (memberId IntegerSource.naturalsId 5)
  requireReference registry [.unit 1, .body, .operand 1] id
  match RealSource.lowerState registry 32 (unitId root 0) with
  | .error (.levels ⟨⟨home, _⟩, .missingExternalSignature _⟩) =>
    unless home == foreignId do throwError "wrong level diagnostic"
  | result => throwError "expected foreign levels to be rejected, got {reprStr (result.map (fun _ => ()))}"
  for (index, path) in [(0, [Step.unit 0, .body]), (1, [.unit 1, .body, .operand 1])] do
    match lowerDefinition registry RealSource.signature 32 (unitId root index) with
    | .error ⟨⟨home, site⟩, .missingPrimitive rejected⟩ =>
      unless home == root && site == path && rejected == id do
        throwError "wrong missing-primitive diagnostic for unit {index}"
    | result => throwError "expected an unadmitted foreign Infinity, got {reprStr (result.map (·.term))}"
  logInfo "Foreign same-named Infinity rejected by levels and at its exact call sites"

-- The integer profile has no Infinity to resolve.
run_cmd Elab.Command.liftTermElabM do
  let source ← parse r"
---- MODULE IntegerOnly ----
EXTENDS Integers
Uses == 1 < Infinity
====
"
  match resolveWith .core ((root, .parsed source [("Integers", IntegerSource.integersId)]) ::
      IntegerSource.inputs) root with
  | .error ⟨_, .unknownName (.ident "Infinity")⟩ => pure ()
  | .error e => throwError "unexpected integer-profile diagnostic {reprStr e}"
  | .ok _ => throwError "expected the integer profile to reject Infinity"
  logInfo "Integer profile does not resolve Infinity"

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

/-- A module that defines its own `Infinity` beside the attested integers. -/
private def shadow : TermElabM Surface.Module := parse r"
---- MODULE Shadow ----
EXTENDS Integers
Infinity == 5
Below == Infinity < 7
Above == 10 < Infinity
====
"

/-- The local `Infinity` expands its own body; the attested `<` sees an integer. -/
private def emitShadow (index : Nat) : TermElabM Lean.Expr := do
  let registry ← resolveGraph (← shadow) [("Integers", IntegerSource.integersId)] RealSource.inputs
  requireReference registry [.unit index, .body] (memberId IntegerSource.naturalsId 5)
  let shadowed := unitId root 0
  unless RealSource.operatorAt shadowed == none do throwError "local Infinity received an interpretation"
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

-- Check the fixed operator lookups once rather than reducing the table
-- again at each invocation of the simplifier.
private theorem op_reals : operatorAt (memberId realsId 0) = some (.inr .reals) := rfl
private theorem op_div : operatorAt (memberId realsId 1) = some (.inr .div) := rfl
private theorem op_infinity : operatorAt (memberId realsId 2) = some (.inr .infinity) := rfl
private theorem op_add : operatorAt (memberId IntegerSource.naturalsId 1) = some (.inr .add) := rfl
private theorem op_sub : operatorAt (memberId IntegerSource.naturalsId 2) = some (.inr .sub) := rfl
private theorem op_lt : operatorAt (memberId IntegerSource.naturalsId 5) = some (.inr .lt) := rfl
private theorem op_gt : operatorAt (memberId IntegerSource.naturalsId 6) = some (.inr .gt) := rfl
private theorem op_le : operatorAt (memberId IntegerSource.naturalsId 7) = some (.inr .le) := rfl
private theorem op_ge : operatorAt (memberId IntegerSource.naturalsId 8) = some (.inr .ge) := rfl
private theorem op_interval :
    operatorAt (memberId IntegerSource.naturalsId 11) = some (.inr .interval) := rfl
private theorem op_neg : operatorAt (memberId IntegerSource.integersId 1) = some (.inr .neg) := rfl
private theorem op_integers :
    operatorAt (memberId IntegerSource.integersId 0) = some (.inl .integers) := rfl

/-- Unfold the lowered term to the tagged operations on real numerals and `Infinity`. -/
macro "simpInfinity" : tactic =>
  `(tactic| simp (disch := norm_num) only [eval, DataElab.Term.eval, DataElab.Term.evalList,
    Policy.numeral_eq, Bool.false_eq_true, ite_false, Policy.ofProp_eq, Policy.mem_value,
    external_real_apply _ op_reals, external_real_apply _ op_div,
    external_real_apply _ op_infinity, external_real_apply _ op_add,
    external_real_apply _ op_sub, external_real_apply _ op_lt,
    external_real_apply _ op_gt, external_real_apply _ op_le,
    external_real_apply _ op_ge, external_real_apply _ op_interval,
    external_real_apply _ op_neg, external_integer_apply _ op_integers,
    reals_apply, div_apply, infinity_apply, RealSource.add_apply, RealSource.sub_apply,
    RealSource.neg_apply, le_apply, ge_apply, lt_apply, gt_apply, interval_apply,
    Policy.integers_apply, integer_nat, Value.div_real, Value.realNeg_real, Nat.cast_one,
    Value.extendedLe_real, Value.extendedLt_real, Value.extendedLe_real_infinity,
    Value.extendedLe_infinity_real, Value.extendedLt_real_infinity, Value.extendedLt_infinity_real,
    Value.extendedLe_self, Value.extendedLt_self, Nat.cast_ofNat])

/-- `Infinity` evaluates to the designated value. -/
theorem parsed_infinity : eval policy valuation (by_elab emitReal 0) = Value.infinity := by
  simpInfinity

/-- Distinguishability: `Infinity` is in neither `Real` nor `Int`, and differs
from `1.5` and `0`; `Infinity = Infinity` holds. -/
theorem parsed_distinct :
    eval policy valuation (by_elab emitReal 1) = Value.boolean false ∧
      eval policy valuation (by_elab emitReal 2) = Value.boolean false ∧
      eval policy valuation (by_elab emitReal 3) = Value.boolean false ∧
      eval policy valuation (by_elab emitReal 4) = Value.boolean false ∧
      eval policy valuation (by_elab emitReal 5) = Value.boolean true := by
  simpInfinity
  refine ⟨?_, ?_, ?_, ?_, ofProp_of trivial⟩
  · rw [Value.mem_set]
    exact ofProp_of_not Value.infinity_not_mem_reals
  · rw [Value.mem_set]
    exact ofProp_of_not Value.infinity_not_mem_integers
  · exact ofProp_of_not (Value.real_ne_infinity _).symm
  · exact ofProp_of_not (Value.real_ne_infinity _).symm

/-- A real is below `Infinity`: `1.5 < Infinity`, `-2 \leq Infinity`,
`Infinity > 0.25` and `Infinity \geq 7` hold. -/
theorem parsed_above_reals :
    eval policy valuation (by_elab emitReal 6) = Value.boolean true ∧
      eval policy valuation (by_elab emitReal 7) = Value.boolean true ∧
      eval policy valuation (by_elab emitReal 8) = Value.boolean true ∧
      eval policy valuation (by_elab emitReal 9) = Value.boolean true := by
  simpInfinity
  exact ⟨trivial, trivial, trivial, trivial⟩

/-- `Infinity` is not below a real: `Infinity < 1.5`, `Infinity \leq -0.5`,
`3 > Infinity` and `0.5 \geq Infinity` are `FALSE`. -/
theorem parsed_not_below_reals :
    eval policy valuation (by_elab emitReal 10) = Value.boolean false ∧
      eval policy valuation (by_elab emitReal 11) = Value.boolean false ∧
      eval policy valuation (by_elab emitReal 12) = Value.boolean false ∧
      eval policy valuation (by_elab emitReal 13) = Value.boolean false := by
  simpInfinity
  exact ⟨trivial, trivial, trivial, trivial⟩

/-- `Infinity` against itself: `\leq` and `\geq` by the reflexive arm, and `<`
and `>` are `FALSE` because `Infinity # Infinity` is `FALSE`. -/
theorem parsed_self :
    eval policy valuation (by_elab emitReal 14) = Value.boolean true ∧
      eval policy valuation (by_elab emitReal 15) = Value.boolean true ∧
      eval policy valuation (by_elab emitReal 16) = Value.boolean false ∧
      eval policy valuation (by_elab emitReal 17) = Value.boolean false := by
  simpInfinity
  exact ⟨trivial, trivial, trivial, trivial⟩

/-- Finite comparisons are unchanged: `0.5 < 1` and `2 \leq 3` hold. -/
theorem parsed_finite :
    eval policy valuation (by_elab emitReal 18) = Value.boolean true ∧
      eval policy valuation (by_elab emitReal 19) = Value.boolean true := by
  simpInfinity
  exact ⟨ofProp_of (by norm_num), ofProp_of (by norm_num)⟩

/-- `Infinity` against a non-real other than itself keeps the `.le` policy:
`Infinity \leq {}` and `TRUE \leq Infinity`. -/
theorem parsed_order_policy :
    eval policy valuation (by_elab emitReal 20) =
        policy.numeric .le [Value.infinity, Value.set (SetData.enum [])] ∧
      eval policy valuation (by_elab emitReal 21) =
        policy.numeric .le [Value.boolean true, Value.infinity] := by
  simpInfinity
  refine ⟨Value.extendedLe_bad _ (.inl Value.asReal_infinity) (Value.set_ne_infinity _).symm
      (fun _ => Value.asReal_set _) (fun h => absurd h (Value.set_ne_infinity _)), ?_⟩
  exact Value.extendedLe_bad _ (.inl (Value.asReal_boolean _)) (Value.boolean_ne_infinity _)
    (fun h => absurd h (Value.boolean_ne_infinity _)) (fun _ => Value.asReal_boolean _)

/-- No arithmetic on `Infinity` is inferred: `Infinity + 1`, `-Infinity`,
`1 - Infinity`, `1 .. Infinity` and `Infinity / 2` reach the fixed policy on
the original operands. -/
theorem parsed_arithmetic_policy :
    eval policy valuation (by_elab emitReal 22) =
        policy.numeric .add [Value.infinity, Value.real 1] ∧
      eval policy valuation (by_elab emitReal 23) = policy.numeric .intNeg [Value.infinity] ∧
      eval policy valuation (by_elab emitReal 24) =
        policy.numeric .sub [Value.real 1, Value.infinity] ∧
      eval policy valuation (by_elab emitReal 25) =
        policy.numeric .interval [Value.real 1, Value.infinity] ∧
      eval policy valuation (by_elab emitReal 26) =
        policy.numeric .div [Value.infinity, Value.real 2] := by
  simpInfinity
  exact ⟨Value.realAdd_bad_left _ Value.asReal_infinity, Value.realNeg_bad _ Value.asReal_infinity,
    by simp [Value.realSub],
    Value.realInterval_bad_right _ Value.asReal_infinity, Value.div_bad_left _ Value.asReal_infinity⟩

/-- A local `Infinity == 5` is an ordinary integer for the attested `<`. -/
theorem parsed_shadow :
    eval policy valuation (by_elab emitShadow 1) = Value.boolean true ∧
      eval policy valuation (by_elab emitShadow 2) = Value.boolean false := by
  simpInfinity
  exact ⟨ofProp_of (by norm_num), ofProp_of_not (by norm_num)⟩

/-- The integer-only profile is unchanged at the attested `\leq`: `1 \leq Infinity`
keeps its policy call there, while the real profile returns `TRUE`. -/
theorem parsed_integer_profile_order :
    (IntegerSource.external policy (memberId IntegerSource.naturalsId 7) 2 (by decide)).apply
        [Value.integer 1, Value.infinity] =
      policy.numeric .le [Value.integer 1, Value.infinity] ∧
    (RealSource.external policy (memberId IntegerSource.naturalsId 7) 2 (by decide)).apply
        [Value.integer 1, Value.infinity] = Value.boolean true := by
  refine ⟨integer_external_le_infinity policy rfl _ 1, ?_⟩
  rw [← Value.real_intCast 1]
  exact (external_le_infinity policy rfl _ _).1

open Lean in
run_cmd do
  let declarations := [``RealSource.lowerState, ``RealSource.external,
    ``RealSource.external_conservative, ``RealSource.operatorAt_infinity,
    ``RealSource.external_le_infinity, ``RealSource.integer_external_le_infinity,
    ``Value.real_ne_infinity, ``Value.integer_ne_infinity, ``Value.boolean_ne_infinity,
    ``Value.set_ne_infinity, ``Value.function_ne_infinity, ``Value.character_ne_infinity,
    ``Value.string_ne_infinity, ``Value.asReal_infinity, ``Value.asInt_infinity,
    ``Value.infinity_not_mem_reals, ``Value.infinity_not_mem_integers,
    ``Value.extendedLe_real, ``Value.extendedLt_real, ``Value.extendedLe_real_infinity,
    ``Value.extendedLe_infinity_real, ``Value.extendedLt_real_infinity,
    ``Value.extendedLt_infinity_real, ``Value.extendedLe_self, ``Value.extendedLt_self,
    ``Value.extendedLe_eq_realLe, ``Value.extendedLt_eq_realLt, ``Value.extendedLe_bad,
    ``Value.extendedLe_eq_le, ``Value.extendedLt_eq_lt, ``Value.extendedLe_integer,
    ``Value.extendedLt_integer, ``Value.le_integer_infinity,
    ``ProtoReals.infinities_infinity, ``ProtoReals.pinnedInfinity_infinity,
    ``ProtoReals.leArms_extendedLe, ``ProtoReals.LeArms.eq_extendedLe,
    ``parsed_infinity, ``parsed_distinct, ``parsed_above_reals, ``parsed_not_below_reals,
    ``parsed_self, ``parsed_finite, ``parsed_order_policy, ``parsed_arithmetic_policy,
    ``parsed_shadow, ``parsed_integer_profile_order]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  logInfo m!"Transitive axiom audit passed for {declarations.length} Infinity declarations"

end Silmaril.Logic.Temporal.TLA.SourceAcceptance.RealInfinity
