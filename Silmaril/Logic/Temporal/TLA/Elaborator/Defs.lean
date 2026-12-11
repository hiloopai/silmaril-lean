module

public import Silmaril.Logic.Temporal.TLA.Kernel.Defs
public import Silmaril.Logic.Temporal.TLA.SortConstraints.Defs
public import Silmaril.Logic.Temporal.TLA.SortInference.Defs
public import Silmaril.Logic.Temporal.TLA.Surface.Defs

/-! # Scalar and temporal TLA+ surface elaboration

Check ordered declarations and elaborate scalar expressions and temporal formulas.
See `docs/projects/logic/tla-elaborator.md` for the fragment and import contract.
-/

public section

namespace Silmaril.Logic.Temporal.TLA.Elaborator

open Surface (Expr Ident)
open Kernel (Scalar Value Scope State StatePredicate StepPredicate Term)

/-- Caller-supplied sorts for exactly the module's flexible variables. -/
abbrev Signature := List (Ident × Scalar)

/-- A state is indexed by declared variable name and sort. Module checking rejects
repeated names before using this scope. -/
@[expose] def Signature.scope (signature : Signature) : Scope where
  rigid _ := Empty
  flex sort := { name : Ident // signature.lookup name = some sort }

@[expose] def Signature.noRigid (signature : Signature) : Kernel.RigidEnv signature.scope :=
  fun _ name => nomatch name

/-- Identities of the supported libraries in the pinned Apalache distribution.
Passing an identity attests that imports of that name resolve to that library. -/
inductive StandardModule where
  | integers | sequences | finiteSets | tlc | apalache | variants
  deriving DecidableEq, Repr

def StandardModule.moduleName : StandardModule → Ident
  | .integers => "Integers"
  | .sequences => "Sequences"
  | .finiteSets => "FiniteSets"
  | .tlc => "TLC"
  | .apalache => "Apalache"
  | .variants => "Variants"

inductive Diagnostic where
  | unresolvedImport (name : Ident)
  | duplicateImport (name : Ident)
  | selfImport (name : Ident)
  | duplicateSort (name : Ident)
  | missingSort (name : Ident)
  | unexpectedSort (name : Ident)
  | conflictingName (name : Ident)
  | unknownName (name : Ident)
  | nameOutsideFragment (name : Ident)
  | expectedOperator (name : Ident)
  | arityMismatch (name : Ident) (expected actual : Nat)
  | typeMismatch (expected actual : Scalar)
  | actionInState (name : Ident)
  | actionInObservation
  | actionInTemporal
  | temporalInScalar
  | tupleInScalar
  | expectedTemporal (name : Ident)
  | primeOfAction
  | actionArgument (name : Ident)
  | requiresImport (operator : String) (library : StandardModule)
  | unsupportedOperator (spelling : String)
  | unsupportedExpression (form : String)
  | unsupportedDeclaration (form : String)
  | inDefinition (name : Ident) (cause : Diagnostic)
  deriving DecidableEq

/-- A checked Boolean operator keeps its expression level. The `state` case
includes constant expressions. -/
inductive CheckedPredicate (Γ : Scope) where
  | state (predicate : StatePredicate Γ)
  | action (predicate : StepPredicate Γ)

-- Tag the components so observations preserve both their scalar sorts and order.
abbrev Observation (Γ : Scope) := Kernel.StateExpr Γ (List (Int ⊕ Bool))

/-- Checked source temporal formulas. Scalar leaves retain their scoped kernel
meanings. Each bracket and fairness clause carries its own observation. -/
inductive TemporalFormula (Γ : Scope) where
  | state (predicate : StatePredicate Γ)
  | conj (left right : TemporalFormula Γ)
  | alwaysBracket (step : StepPredicate Γ) (observe : Observation Γ)
  | weakFair (step : StepPredicate Γ) (observe : Observation Γ)
  | strongFair (step : StepPredicate Γ) (observe : Observation Γ)

namespace TemporalFormula

variable {Γ : Scope}

/-- Lower to the standalone TLA semantics at a fixed rigid environment. -/
@[expose] def toFormula (ρ : Kernel.RigidEnv Γ) : TemporalFormula Γ → Formula (State Γ)
  | .state p => .state (p.toStatePred.eval ρ)
  | .conj p q => .conj (p.toFormula ρ) (q.toFormula ρ)
  | .alwaysBracket step observe => .alwaysBracket (step.toAction ρ) (observe ρ)
  | .weakFair step observe => Formula.weakFair (step.toAction ρ) (observe ρ)
  | .strongFair step observe => Formula.strongFair (step.toAction ρ) (observe ρ)

private def weakenRigid (sort : Scalar) : TemporalFormula Γ → TemporalFormula (Γ.bindRigid sort)
  | .state p => .state (p.weakenRigid sort)
  | .conj p q => .conj (p.weakenRigid sort) (q.weakenRigid sort)
  | .alwaysBracket p e => .alwaysBracket (p.weakenRigid sort) (e.weakenRigid sort)
  | .weakFair p e => .weakFair (p.weakenRigid sort) (e.weakenRigid sort)
  | .strongFair p e => .strongFair (p.weakenRigid sort) (e.weakenRigid sort)

end TemporalFormula

structure CheckedModule (signature : Signature) where
  private mk ::
  predicate : Ident → Except Diagnostic (CheckedPredicate signature.scope)
  temporalFormula : Ident → Except Diagnostic (TemporalFormula signature.scope)

@[expose] def CheckedModule.statePredicate {signature : Signature} (checked : CheckedModule signature)
    (name : Ident) : Except Diagnostic (StatePredicate signature.scope) :=
  match checked.predicate name with
  | .ok (.state p) => .ok p
  | .ok (.action _) => .error (.actionInState name)
  | .error e => .error e

/-- State-level predicates in a step read its source. -/
@[expose] def CheckedModule.stepPredicate {signature : Signature} (checked : CheckedModule signature)
    (name : Ident) : Except Diagnostic (StepPredicate signature.scope) :=
  match checked.predicate name with
  | .ok (.state p) => .ok p.current
  | .ok (.action p) => .ok p
  | .error e => .error e

@[expose] def CheckedModule.stateDenotation {signature : Signature} (checked : CheckedModule signature)
    (name : Ident) : Except Diagnostic (General.StatePred Value signature.scope) :=
  (checked.statePredicate name).map Kernel.Predicate.toStatePred

@[expose] def CheckedModule.actionDenotation {signature : Signature} (checked : CheckedModule signature)
    (name : Ident) : Except Diagnostic (General.Action Value signature.scope) :=
  (checked.stepPredicate name).map Kernel.Predicate.toAction

private def StandardModule.exportedNames : StandardModule → List Ident
  | .integers => ["Nat", "Int"]
  | .sequences => ["Seq", "Len", "Append", "Head", "Tail", "SubSeq", "SelectSeq"]
  | .finiteSets => ["IsFiniteSet", "Cardinality"]
  | .tlc => ["Print", "PrintT", "Assert", "JavaTime", "TLCGet", "TLCSet", "Permutations",
      "SortSeq", "RandomElement", "Any", "ToString", "TLCEval"]
  | .apalache => ["Gen", "Guess", "SetAsFun", "MkSeq", "FunAsSeq", "Skolem", "Expand",
      "ConstCardinality", "ApaFoldSet", "ApaFoldSeqLeft", "Repeat"]
  | .variants => ["UNIT", "Variant", "VariantFilter", "VariantTag", "VariantGetOrElse",
      "VariantGetUnsafe"]

private abbrev Imports := List StandardModule

private def resolveImports (available : Imports) (source : Surface.Module) :
    Except Diagnostic Imports := do
  let mut resolved : Imports := []
  for name in source.extendsModules do
    if name == source.name then throw (.selfImport name)
    let some library := available.find? (fun library => library.moduleName == name)
      | throw (.unresolvedImport name)
    if library ∈ resolved then throw (.duplicateImport name)
    resolved := library :: resolved
  return resolved

private def requireImport (imports : Imports) (op : String) (library : StandardModule) :
    Except Diagnostic Unit :=
  unless library ∈ imports do throw (.requiresImport op library)

private def knownUnsupportedName (imports : Imports) (name : Ident) : Bool :=
  name == "BOOLEAN" || name == "STRING" || imports.any (·.exportedNames.contains name)

private def Meaning (Γ : Scope) (Input : Type) : Scalar → Type
  | .int => Term Γ Input Int
  | .bool => Kernel.Predicate Γ Input

private inductive Checked (Γ : Scope) (sort : Scalar) where
  | state (meaning : Meaning Γ (State Γ) sort)
  | action (meaning : Meaning Γ (State Γ × State Γ) sort)

private abbrev ScalarExpr (Γ : Scope) := (sort : Scalar) × Checked Γ sort

private variable {Γ : Scope} {a b c : Scalar}

private def Meaning.ofTerm {Input : Type} (sort : Scalar) (term : Term Γ Input (Value sort)) :
    Meaning Γ Input sort :=
  match sort with
  | .int => term
  | .bool => Kernel.Predicate.ofBool term

private def Meaning.asTerm {Input : Type} (sort : Scalar) (meaning : Meaning Γ Input sort) :
    Term Γ Input (Value sort) :=
  match sort with
  | .int => meaning
  | .bool => Kernel.Predicate.check meaning

private def Checked.literal (sort : Scalar) (value : Value sort) : Checked Γ sort :=
  .state (Meaning.ofTerm sort (Term.literal value))

private def Checked.toStep : Checked Γ a → Meaning Γ (State Γ × State Γ) a
  | .action e => e
  | .state e => match a with
    | .int => Term.current e
    | .bool => Kernel.Predicate.current e

private def Checked.prime : Checked Γ a → Except Diagnostic (Checked Γ a)
  | .action _ => throw .primeOfAction
  | .state e => pure (.action (match a with
    | .int => Term.next e
    | .bool => Kernel.Predicate.next e))

private def Checked.map (f : ∀ {Input}, Meaning Γ Input a → Meaning Γ Input b) :
    Checked Γ a → Checked Γ b
  | .state e => .state (f e)
  | .action e => .action (f e)

private def Checked.combine
    (f : ∀ {Input}, Meaning Γ Input a → Meaning Γ Input b → Meaning Γ Input c)
    (left : Checked Γ a) (right : Checked Γ b) : Checked Γ c :=
  match left, right with
  | .state l, .state r => .state (f l r)
  | l, r => .action (f l.toStep r.toStep)

private def Meaning.ite {Input : Type} (sort : Scalar) (test : Kernel.Predicate Γ Input)
    (yes no : Meaning Γ Input sort) : Meaning Γ Input sort :=
  match sort with
  | .int => Term.ite test yes no
  | .bool => (test.and yes).or (test.not.and no)

private def Checked.ite (test : Checked Γ .bool) (yes no : Checked Γ a) : Checked Γ a :=
  match test, yes, no with
  | .state t, .state y, .state n => .state (Meaning.ite a t y n)
  | t, y, n => .action (Meaning.ite a t.toStep y.toStep n.toStep)

private def Checked.weaken (sort : Scalar) : Checked Γ a → Checked (Γ.bindRigid sort) a
  | .state e => .state (match a with
    | .int => Term.weakenRigid e sort
    | .bool => Kernel.Predicate.weakenRigid e sort)
  | .action e => .action (match a with
    | .int => Term.weakenRigid e sort
    | .bool => Kernel.Predicate.weakenRigid e sort)

private def Checked.expect (e : ScalarExpr Γ) (expected : Scalar) :
    Except Diagnostic (Checked Γ expected) :=
  if h : e.1 = expected then pure (h ▸ e.2) else throw (.typeMismatch expected e.1)

private def Checked.existsIn (values : List (Value a)) :
    Checked (Γ.bindRigid a) .bool → Checked Γ .bool
  | .state p => .state (Kernel.Predicate.existsIn (Term.literal values) p)
  | .action p => .action (Kernel.Predicate.existsIn (Term.literal values) p)

private def compareScalars (negated : Bool) (left right : ScalarExpr Γ) :
    Except Diagnostic (ScalarExpr Γ) := do
  let r ← Checked.expect right left.1
  return ⟨.bool, left.2.combine (fun l r =>
    let equal := Kernel.Predicate.eq (Meaning.asTerm left.1 l) (Meaning.asTerm left.1 r)
    if negated then equal.not else equal) r⟩

private def elabInfix (imports : Imports) (op : String) (left right : ScalarExpr Γ) :
    Except Diagnostic (ScalarExpr Γ) := do
  match op with
  | "=" => compareScalars false left right
  | "#" | "/=" | "≠" => compareScalars true left right
  | ":=" | "≔" =>
    requireImport imports op .apalache
    compareScalars false left right
  | "/\\" | "\\land" | "∧" => boolean Kernel.Predicate.and
  | "\\/" | "\\lor" | "∨" => boolean Kernel.Predicate.or
  | "=>" | "⇒" => boolean Kernel.Predicate.implies
  | "<=>" | "\\equiv" | "≡" | "⇔" => boolean Kernel.Predicate.iff
  | "+" => integer .int Term.add
  | "-" => integer .int Term.sub
  | "*" => integer .int Term.mul
  | "<" => integer .bool Kernel.Predicate.lt
  | ">" => integer .bool (fun l r => Kernel.Predicate.lt r l)
  | "<=" | "=<" | "\\leq" | "≤" => integer .bool Kernel.Predicate.le
  | ">=" | "\\geq" | "≥" => integer .bool (fun l r => Kernel.Predicate.le r l)
  | _ => throw (.unsupportedOperator op)
where
  boolean (f : ∀ {Input}, Meaning Γ Input .bool → Meaning Γ Input .bool → Meaning Γ Input .bool) :
      Except Diagnostic (ScalarExpr Γ) := do
    return ⟨.bool, (← Checked.expect left .bool).combine f (← Checked.expect right .bool)⟩
  integer (sort : Scalar)
      (f : ∀ {Input}, Meaning Γ Input .int → Meaning Γ Input .int → Meaning Γ Input sort) :
      Except Diagnostic (ScalarExpr Γ) := do
    requireImport imports op .integers
    return ⟨sort, (← Checked.expect left .int).combine f (← Checked.expect right .int)⟩

private inductive CheckedValue (Γ : Scope) where
  | scalar (value : ScalarExpr Γ)
  | tuple (value : Observation Γ)
  | temporal (value : TemporalFormula Γ)

private def CheckedValue.asScalar : CheckedValue Γ → Except Diagnostic (ScalarExpr Γ)
  | .scalar value => pure value
  | .tuple _ => throw .tupleInScalar
  | .temporal _ => throw .temporalInScalar

private def CheckedValue.weaken (sort : Scalar) : CheckedValue Γ → CheckedValue (Γ.bindRigid sort)
  | .scalar ⟨a, value⟩ => .scalar ⟨a, value.weaken sort⟩
  | .tuple value => .tuple (value.weakenRigid sort)
  | .temporal value => .temporal (value.weakenRigid sort)

/-- `Γ` under further rigid binders of `sorts`, outermost first. -/
private def extendRigid (Γ : Scope) : List Scalar → Scope
  | [] => Γ
  | sort :: rest => extendRigid (Γ.bindRigid sort) rest

/-- A first-order operator with `arity` scalar parameters. `apply ext actuals`
elaborates its body under `ext` further rigid binders, in the scope of its
definition with each parameter bound to the meaning of its actual. No syntax is
substituted, so names in the body cannot be captured by binders at the call. -/
private structure FirstOrder (Γ : Scope) where
  arity : Nat
  apply : (ext : List Scalar) → List (ScalarExpr (extendRigid Γ ext)) →
    Except Diagnostic (CheckedValue (extendRigid Γ ext))

private def FirstOrder.weaken (sort : Scalar) (operator : FirstOrder Γ) :
    FirstOrder (Γ.bindRigid sort) :=
  ⟨operator.arity, fun ext => operator.apply (sort :: ext)⟩

/-- Variables, rigid names and parameters are values. Nullary definitions are
operator values. Parameterized definitions are first-order operators. -/
private inductive Binding (Γ : Scope) where
  | value (isOperator : Bool) (value : CheckedValue Γ)
  | firstOrder (operator : FirstOrder Γ)

private def Binding.weaken (sort : Scalar) : Binding Γ → Binding (Γ.bindRigid sort)
  | .value isOperator checked => .value isOperator (checked.weaken sort)
  | .firstOrder operator => .firstOrder (operator.weaken sort)

private abbrev Locals (Γ : Scope) := List (Ident × Binding Γ)

private def weakenLocals (sort : Scalar) (locals : Locals Γ) : Locals (Γ.bindRigid sort) :=
  locals.map fun (key, binding) => (key, binding.weaken sort)

private def ensureFresh (imports : Imports) (locals : Locals Γ) (name : Ident) :
    Except Diagnostic Unit := do
  if name == "TRUE" || name == "FALSE" || knownUnsupportedName imports name ||
      (locals.lookup name).isSome then
    throw (.conflictingName name)

/-- A resolved reference: a value, or a first-order operator awaiting its actuals. -/
private inductive Resolved (Γ : Scope) where
  | value (value : CheckedValue Γ)
  | call (operator : FirstOrder Γ)

/-- Resolve a name and check its arity, before any actual is elaborated. -/
private def resolveHead (imports : Imports) (locals : Locals Γ) (name : Ident) (argc : Nat) :
    Except Diagnostic (Resolved Γ) := do
  let value ← match locals.lookup name with
    | some (.value _ value) => pure value
    | some (.firstOrder operator) =>
      if argc != operator.arity then throw (.arityMismatch name operator.arity argc)
      return .call operator
    | none => match name with
      | "TRUE" => pure (.scalar ⟨.bool, Checked.literal .bool true⟩)
      | "FALSE" => pure (.scalar ⟨.bool, Checked.literal .bool false⟩)
      | _ => if knownUnsupportedName imports name then throw (.nameOutsideFragment name)
             else throw (.unknownName name)
  if argc != 0 then throw (.arityMismatch name 0 argc)
  return .value value

/-- Apply a first-order operator at the scope of the call. Errors in its body
carry the operator's name. -/
private def FirstOrder.call (operator : FirstOrder Γ) (name : Ident) (actuals : List (ScalarExpr Γ)) :
    Except Diagnostic (CheckedValue Γ) :=
  (operator.apply [] actuals).mapError (.inDefinition name)

private def setElement (imports : Imports) : Expr → Except Diagnostic ((sort : Scalar) × Value sort)
  | .literal (.natural n) => pure ⟨.int, Int.ofNat n⟩
  | .prefix .minus (.literal (.natural n)) => do
    requireImport imports "unary -" .integers
    return ⟨.int, -Int.ofNat n⟩
  | .ref (.operator (.ident "FALSE")) [] [] => pure ⟨.bool, false⟩
  | .ref (.operator (.ident "TRUE")) [] [] => pure ⟨.bool, true⟩
  | _ => throw (.unsupportedExpression "nonliteral finite-set element")

private def bindRigid (locals : Locals Γ) (name : Ident) (sort : Scalar) : Locals (Γ.bindRigid sort) :=
  let value := Kernel.Term.rigid (a := sort) (Γ.rigid.fresh sort)
  (name, .value false (.scalar ⟨sort, .state (Meaning.ofTerm sort value)⟩)) :: weakenLocals sort locals

mutual

private def elabExpr {Γ : Scope} (imports : Imports) (expr : Expr) (locals : Locals Γ) :
    Except Diagnostic (ScalarExpr Γ) := do
  match expr with
  | .ref (.operator (.ident name)) args [] =>
    match ← resolveHead imports locals name args.length with
    | .value value => value.asScalar
    | .call operator => (← operator.call name (← elabActuals imports name args locals)).asScalar
  | .ref .. => throw (.unsupportedExpression "qualified, symbolic or proof reference")
  | .literal (.natural n) => pure ⟨.int, Checked.literal .int (Int.ofNat n)⟩
  | .prefix .minus arg =>
    requireImport imports "unary -" .integers
    return ⟨.int, (← Checked.expect (← elabExpr imports arg locals) .int).map (a := .int) Term.neg⟩
  | .prefix .negation arg =>
    let p ← Checked.expect (← elabExpr imports arg locals) .bool
    return ⟨.bool, p.map (a := .bool) Kernel.Predicate.not⟩
  | .infix (.symbol op) left right =>
    elabInfix imports op (← elabExpr imports left locals) (← elabExpr imports right locals)
  | .postfix .prime arg =>
    let ⟨sort, meaning⟩ ← elabExpr imports arg locals
    return ⟨sort, ← meaning.prime⟩
  | .ifThenElse test yes no =>
    let condition ← Checked.expect (← elabExpr imports test locals) .bool
    let ⟨sort, yes⟩ ← elabExpr imports yes locals
    let no ← Checked.expect (← elabExpr imports no locals) sort
    return ⟨sort, condition.ite yes no⟩
  | .junction kind items => return ⟨.bool, ← elabJunction imports kind items locals⟩
  | .rigidQuant .exists (.bounded [⟨.names [name], .setEnum (first :: rest)⟩]) body =>
    ensureFresh imports locals name
    let ⟨sort, value⟩ ← setElement imports first
    let values ← rest.mapM fun expr => do
      let ⟨actual, value⟩ ← setElement imports expr
      if h : actual = sort then pure (h ▸ value) else throw (.typeMismatch sort actual)
    let p ← Checked.expect (← elabExpr (Γ := Γ.bindRigid sort) imports body (bindRigid locals name sort)) .bool
    return ⟨.bool, Checked.existsIn (value :: values) p⟩
  | .rigidQuant .. => throw (.unsupportedExpression "rigid quantifier outside the literal-set fragment")
  | .action .. => throw (.unsupportedExpression "action bracket")
  | .fairness .. => throw (.unsupportedExpression "fairness")
  | .except .. | .oldValue => throw (.unsupportedExpression "EXCEPT or @")
  | _ => throw (.unsupportedExpression "scalar state/action fragment")
termination_by structural expr

private def elabJunction {Γ : Scope} (imports : Imports) (kind : Surface.Junction) (items : List Expr)
    (locals : Locals Γ) : Except Diagnostic (Checked Γ .bool) := do
  match items with
  | [] => throw (.unsupportedExpression "empty junction")
  | [item] => Checked.expect (← elabExpr imports item locals) .bool
  | item :: rest =>
    let p ← Checked.expect (← elabExpr imports item locals) .bool
    let q ← elabJunction imports kind rest locals
    return match kind with
    | .conjunction => p.combine (a := .bool) (b := .bool) Kernel.Predicate.and q
    | .disjunction => p.combine (a := .bool) (b := .bool) Kernel.Predicate.or q
termination_by structural items

/-- Actuals of a first-order call: scalar expressions of at most state level,
elaborated at the call. An action-level actual is rejected, so a prime in the
callee's body never applies to an action. -/
private def elabActuals {Γ : Scope} (imports : Imports) (name : Ident) (args : List Surface.OpArg)
    (locals : Locals Γ) : Except Diagnostic (List (ScalarExpr Γ)) := do
  match args with
  | [] => pure []
  | .expr arg :: rest =>
    let actual ← match ← elabExpr imports arg locals with
      | ⟨sort, .state meaning⟩ => pure (⟨sort, .state meaning⟩ : ScalarExpr Γ)
      | ⟨_, .action _⟩ => throw (.actionArgument name)
    return actual :: (← elabActuals imports name rest locals)
  | _ :: _ => throw (.unsupportedExpression "operator or LAMBDA argument")
termination_by structural args

end

private def resolveName (imports : Imports) (locals : Locals Γ) (name : Ident) (args : List Surface.OpArg) :
    Except Diagnostic (CheckedValue Γ) := do
  match ← resolveHead imports locals name args.length with
  | .value value => pure value
  | .call operator => operator.call name (← elabActuals imports name args locals)

private def observationComponent : ScalarExpr Γ →
    Except Diagnostic (Kernel.StateExpr Γ (Int ⊕ Bool))
  | ⟨.int, .state value⟩ => pure (Term.map Sum.inl (Meaning.asTerm .int value))
  | ⟨.bool, .state value⟩ => pure (Term.map Sum.inr (Meaning.asTerm .bool value))
  | ⟨_, .action _⟩ => throw .actionInObservation

private def elabTuple (imports : Imports) (items : List Expr) (locals : Locals Γ) :
    Except Diagnostic (Observation Γ) := do
  if items.isEmpty then throw (.unsupportedExpression "empty observation tuple")
  let components ← items.mapM fun item => do
    observationComponent (← elabExpr imports item locals)
  return Term.enumeration components

private def elabObservation (imports : Imports) (expr : Expr) (locals : Locals Γ) :
    Except Diagnostic (Observation Γ) := do
  match expr with
  | .tuple items => elabTuple imports items locals
  | .ref (.operator (.ident name)) args [] =>
    match ← resolveName imports locals name args with
    | .tuple observation => pure observation
    | value => return Term.enumeration [← observationComponent (← value.asScalar)]
  | _ => return Term.enumeration [← observationComponent (← elabExpr imports expr locals)]

private def elabStep (imports : Imports) (expr : Expr) (locals : Locals Γ) :
    Except Diagnostic (StepPredicate Γ) := do
  return (← Checked.expect (← elabExpr imports expr locals) .bool).toStep

private def CheckedValue.asFormula : CheckedValue Γ → Except Diagnostic (TemporalFormula Γ)
  | .temporal formula => pure formula
  | value => do
    match ← Checked.expect (← value.asScalar) .bool with
    | .state p => return .state p
    | .action _ => throw .actionInTemporal

private def CheckedValue.conj (left right : CheckedValue Γ) : Except Diagnostic (CheckedValue Γ) := do
  match left, right with
  | .temporal _, _ | _, .temporal _ =>
    let p ← left.asFormula
    let q ← right.asFormula
    return .temporal (.conj p q)
  | _, _ =>
    let p ← Checked.expect (← left.asScalar) .bool
    let q ← Checked.expect (← right.asScalar) .bool
    return .scalar ⟨.bool, p.combine (a := .bool) (b := .bool) Kernel.Predicate.and q⟩

mutual

private def elabDefinition (imports : Imports) (expr : Expr) (locals : Locals Γ) :
    Except Diagnostic (CheckedValue Γ) := do
  match expr with
  | .prefix .always (.action .square action observation) =>
    return .temporal (TemporalFormula.alwaysBracket (← elabStep imports action locals)
      (← elabObservation imports observation locals))
  | .fairness kind observation action =>
    let observe ← elabObservation imports observation locals
    let step ← elabStep imports action locals
    return .temporal (match kind with
      | .weak => TemporalFormula.weakFair step observe
      | .strong => TemporalFormula.strongFair step observe)
  | .infix (.symbol "/\\") left right
  | .infix (.symbol "\\land") left right
  | .infix (.symbol "∧") left right =>
    (← elabDefinition imports left locals).conj (← elabDefinition imports right locals)
  | .junction .conjunction items => elabConjunction imports items locals
  | .ref (.operator (.ident name)) args [] => resolveName imports locals name args
  | .tuple items => return .tuple (← elabTuple imports items locals)
  | _ => return .scalar (← elabExpr imports expr locals)
termination_by structural expr

private def elabConjunction (imports : Imports) (items : List Expr) (locals : Locals Γ) :
    Except Diagnostic (CheckedValue Γ) := do
  match items with
  | [] => throw (.unsupportedExpression "empty junction")
  | [item] =>
    match ← elabDefinition imports item locals with
    | .temporal p => return .temporal p
    | value => return .scalar ⟨.bool, ← Checked.expect (← value.asScalar) .bool⟩
  | item :: rest => (← elabDefinition imports item locals).conj (← elabConjunction imports rest locals)
termination_by structural items

end

/-- The most parameters a first-order definition may have when its body is
outside the inferred fragment: admission then tries every assignment of `Int`
and `Bool` to them. -/
def maxParameters : Nat := 8

/-- Parameters are distinct first-order identifiers, fresh against the
definition's scope and its own name. -/
private def firstOrderParameters (imports : Imports) (locals : Locals Γ) (name : Ident)
    (parameters : List Surface.OperatorDecl) : Except Diagnostic (List Ident) := do
  let mut names : List Ident := []
  for parameter in parameters do
    let .ident parameter 0 := parameter
      | throw (.unsupportedDeclaration "definition with an operator parameter")
    ensureFresh imports locals parameter
    if parameter == name || parameter ∈ names then throw (.conflictingName parameter)
    names := names ++ [parameter]
  return names

private def bindParameters : List Ident → List (ScalarExpr Γ) → Locals Γ → Locals Γ
  | name :: names, actual :: actuals, locals =>
    (name, .value false (.scalar actual)) :: bindParameters names actuals locals
  | _, _, locals => locals

private def extendLocals : {Γ : Scope} → (ext : List Scalar) → Locals Γ → Locals (extendRigid Γ ext)
  | _, [], locals => locals
  | _, sort :: rest, locals => extendLocals rest (weakenLocals sort locals)

/-- The body sees exactly its parameters and the declarations before it. The
definition is not in its own scope, so it cannot be recursive. -/
private def firstOrder (imports : Imports) (parameters : List Ident) (body : Expr)
    (locals : Locals Γ) : FirstOrder Γ where
  arity := parameters.length
  apply ext actuals := elabDefinition imports body (bindParameters parameters actuals (extendLocals ext locals))

/-- The parameter sorts. -/
private def scalars : List Scalar := [.int, .bool]

/-- Every assignment of `Int` and `Bool` to `n` parameters, all-`Int` first. -/
private def sortings (n : Nat) : List (List Scalar) := SortConstraints.assignments scalars n

private def extendScalar : {Γ : Scope} → (ext : List Scalar) → ScalarExpr Γ → ScalarExpr (extendRigid Γ ext)
  | _, [], value => value
  | _, sort :: rest, ⟨a, value⟩ => extendScalar rest ⟨a, value.weaken sort⟩

/-- One fresh rigid name per sort, as state-level actuals. -/
private def rigidParameters : {Γ : Scope} → (sorts : List Scalar) → List (ScalarExpr (extendRigid Γ sorts))
  | _, [] => []
  | Γ, sort :: rest =>
    extendScalar rest ⟨sort, .state (Meaning.ofTerm sort (Kernel.Term.rigid (a := sort) (Γ.rigid.fresh sort)))⟩ ::
      rigidParameters (Γ := Γ.bindRigid sort) rest

/-- A first-order definition is checked when declared: its body must elaborate
with its parameters as fresh rigid names of some sorts. Otherwise the error
for the all-`Int` assignment is reported. -/
private def admit (operator : FirstOrder Γ) : List (List Scalar) → Except Diagnostic Unit
  | [] => pure ()
  | [sorts] => (operator.apply sorts (rigidParameters sorts)).map fun _ => ()
  | sorts :: rest =>
    match operator.apply sorts (rigidParameters sorts) with
    | .ok _ => pure ()
    | .error first => (admit operator rest).mapError fun _ => first

private def FirstOrder.admits (operator : FirstOrder Γ) (sorts : List Scalar) : Bool :=
  match operator.apply sorts (rigidParameters sorts) with
  | .ok _ => true
  | .error _ => false

/-! ### Inferred parameter sorts

A syntactic pass proposes parameter sorts for a body. Scalar positions are
projected to `SortInference.Expr`, whose constraint generator is proved to reflect
and preserve the reference judgment `SortInference.HasSort` (see
`SortInference.Thms`). Above them, a definition-level pass handles the temporal
forms, top-level conjunctions and observation tuples. It does not follow calls.
`SortConstraints.solve` returns a sorting that satisfies the constraints, if there
is one. Admission still elaborates the body at the proposed sorting, so the
proposal never admits a body that elaboration rejects.
-/

open SortConstraints (Constraint)
open SortInference (SortTerm Stop)

private abbrev Infer := SortInference.Gen Scalar

private inductive InferredValue where
  | scalar (sort : SortTerm Scalar)
  | tuple
  | temporal

/-- Names in a body: its rigid binders, its parameters, then its definition's scope. -/
private def inferName (locals : Locals Γ) (parameters : List Ident) (bound : List (Ident × Scalar))
    (name : Ident) : Except Stop InferredValue :=
  match bound.lookup name with
  | some sort => pure (.scalar (.known sort))
  | none => match parameters.idxOf? name with
    | some i => pure (.scalar (.param i))
    | none => match locals.lookup name with
      | some (.value _ (.scalar ⟨sort, _⟩)) => pure (.scalar (.known sort))
      | some (.value _ (.tuple _)) => pure .tuple
      | some (.value _ (.temporal _)) => pure .temporal
      | some (.firstOrder _) => throw .outside
      | none => if name == "TRUE" || name == "FALSE" then pure (.scalar (.known .bool))
                else throw .outside

/-- A name in a scalar position. A tuple or temporal value there cannot be sorted. -/
private def projectName (locals : Locals Γ) (parameters : List Ident) (bound : List (Ident × Scalar))
    (name : Ident) : SortInference.Expr Scalar :=
  match inferName locals parameters bound name with
  | .ok (.scalar (.known sort)) => .known sort
  | .ok (.scalar (.param i)) => .param i
  | .ok _ => .stop .conflict
  | .error reason => .stop reason

private def literalSort : Expr → Option Scalar
  | .literal (.natural _) | .prefix .minus (.literal (.natural _)) => some .int
  | .ref (.operator (.ident "TRUE")) [] [] | .ref (.operator (.ident "FALSE")) [] [] => some .bool
  | _ => none

mutual

/-- The scalar fragment of a body, with names resolved to their sorts. Primes do
not change sorts, so they are dropped. Forms outside the fragment become
`.stop .outside` at the position where they occur, so `SortInference.generate`
visits positions in source order. -/
private def projectExpr (locals : Locals Γ) (parameters : List Ident) (bound : List (Ident × Scalar)) :
    Expr → SortInference.Expr Scalar
  | .ref (.operator (.ident name)) [] [] => projectName locals parameters bound name
  | .literal (.natural _) => .known .int
  | .prefix .minus arg => .unary .int .int (projectExpr locals parameters bound arg)
  | .prefix .negation arg => .unary .bool .bool (projectExpr locals parameters bound arg)
  | .infix (.symbol op) left right =>
    let l := projectExpr locals parameters bound left
    let r := projectExpr locals parameters bound right
    match op with
    | "=" | "#" | "/=" | "≠" | ":=" | "≔" => .eq .bool l r
    | "/\\" | "\\land" | "∧" | "\\/" | "\\lor" | "∨" | "=>" | "⇒" | "<=>" | "\\equiv" | "≡" | "⇔" =>
      .binary .bool .bool l r
    | "+" | "-" | "*" => .binary .int .int l r
    | "<" | ">" | "<=" | "=<" | "\\leq" | "≤" | ">=" | "\\geq" | "≥" => .binary .int .bool l r
    | _ => .after l (.after r (.stop .outside))
  | .postfix .prime arg => projectExpr locals parameters bound arg
  | .ifThenElse test yes no =>
    .ite .bool (projectExpr locals parameters bound test) (projectExpr locals parameters bound yes)
      (projectExpr locals parameters bound no)
  | .junction _ items => projectJunction locals parameters bound items
  | .rigidQuant .exists (.bounded [⟨.names [name], .setEnum (first :: _)⟩]) body =>
    match literalSort first with
    | some sort => .unary .bool .bool (projectExpr locals parameters ((name, sort) :: bound) body)
    | none => .stop .outside
  | _ => .stop .outside
termination_by structural expr => expr

/-- Every item is Boolean, checked left to right. -/
private def projectJunction (locals : Locals Γ) (parameters : List Ident) (bound : List (Ident × Scalar)) :
    List Expr → SortInference.Expr Scalar
  | [] => .stop .outside
  | [item] => .unary .bool .bool (projectExpr locals parameters bound item)
  | item :: rest =>
    .after (.unary .bool .bool (projectExpr locals parameters bound item))
      (projectJunction locals parameters bound rest)
termination_by structural items => items

end

/-- Constraints of a scalar position: the verified generator on its projection. -/
private def inferExpr (locals : Locals Γ) (parameters : List Ident) (bound : List (Ident × Scalar))
    (expr : Expr) : Infer (SortTerm Scalar) :=
  SortInference.generate (projectExpr locals parameters bound expr)

private def inferItems (locals : Locals Γ) (parameters : List Ident) : List Expr → Infer Unit
  | [] => pure ()
  | item :: rest => do
    let _ ← inferExpr locals parameters [] item
    inferItems locals parameters rest

private def inferObservation (locals : Locals Γ) (parameters : List Ident) : Expr → Infer Unit
  | .tuple items => if items.isEmpty then throw .outside else inferItems locals parameters items
  | .ref (.operator (.ident name)) [] [] => do
    match ← StateT.lift (inferName locals parameters [] name) with
    | .temporal => throw .conflict
    | _ => pure ()
  | expr => do let _ ← inferExpr locals parameters [] expr

private def InferredValue.conj : InferredValue → InferredValue → Infer InferredValue
  | .tuple, _ | _, .tuple => throw .conflict
  | .temporal, .temporal => pure .temporal
  | .temporal, .scalar t | .scalar t, .temporal => do t.expect .bool; pure .temporal
  | .scalar s, .scalar t => do s.expect .bool; t.expect .bool; pure (.scalar (.known .bool))

mutual

private def inferDefinition (locals : Locals Γ) (parameters : List Ident) : Expr → Infer InferredValue
  | .prefix .always (.action .square action observation) => do
    (← inferExpr locals parameters [] action).expect .bool
    inferObservation locals parameters observation
    pure .temporal
  | .fairness _ observation action => do
    inferObservation locals parameters observation
    (← inferExpr locals parameters [] action).expect .bool
    pure .temporal
  | .infix (.symbol "/\\") left right
  | .infix (.symbol "\\land") left right
  | .infix (.symbol "∧") left right => do
    (← inferDefinition locals parameters left).conj (← inferDefinition locals parameters right)
  | .junction .conjunction items => inferConjunction locals parameters items
  | .ref (.operator (.ident name)) [] [] => StateT.lift (inferName locals parameters [] name)
  | .tuple items => do
    if items.isEmpty then throw .outside
    inferItems locals parameters items
    pure .tuple
  | expr => return .scalar (← inferExpr locals parameters [] expr)
termination_by structural expr => expr

private def inferConjunction (locals : Locals Γ) (parameters : List Ident) :
    List Expr → Infer InferredValue
  | [] => throw .outside
  | [item] => do
    match ← inferDefinition locals parameters item with
    | .temporal => pure .temporal
    | .tuple => throw .conflict
    | .scalar t => do t.expect .bool; pure (.scalar (.known .bool))
  | item :: rest => do
    (← inferDefinition locals parameters item).conj (← inferConjunction locals parameters rest)
termination_by structural items => items

end

/-- The result of inference: the body is outside the fragment, or the solver's
sorting for its constraints (`none` when they are unsatisfiable). -/
private inductive Inferred where
  | outside
  | sorting (sorts : Option (List Scalar))

private def inferSorting (locals : Locals Γ) (parameters : List Ident) (body : Expr) : Inferred :=
  match (inferDefinition locals parameters body).run [] with
  | .ok (_, constraints) => .sorting (SortConstraints.solve scalars parameters.length constraints)
  | .error .conflict => .sorting none
  | .error .outside => .outside

/-- Admission of a definition with `n` parameters.

* Up to `maxParameters`: the result is exactly `admit` over all `2^n` sortings. An
  inferred sorting is elaborated first, and used only if it is one of those sortings.
  `SortConstraints.solve_sound` says it always is. If it elaborates, `admit`
  succeeds too.
* Above `maxParameters` (only inside the inferred fragment; `checkUnit` refuses
  the rest): the body must elaborate at the inferred sorting, or else at
  all-`Int`. Otherwise the all-`Int` error is reported, as `admit` reports it. -/
private def admitDefinition (operator : FirstOrder Γ) (n : Nat) (inferred : Inferred) :
    Except Diagnostic Unit :=
  let candidates := if n ≤ maxParameters then sortings n else [List.replicate n .int]
  match inferred with
  | .sorting (some sorts) =>
    if (n > maxParameters || sorts ∈ candidates) && operator.admits sorts then pure ()
    else admit operator candidates
  | _ => admit operator candidates

private def addVariable (signature : Signature) (imports : Imports) (name : Ident)
    (locals : Locals signature.scope) : Except Diagnostic (Locals signature.scope) := do
  ensureFresh imports locals name
  match h : signature.lookup name with
  | none => throw (.missingSort name)
  | some sort =>
    let term := Term.flex (Γ := signature.scope) (a := sort) ⟨name, h⟩
    return (name, .value false (.scalar ⟨sort, .state (Meaning.ofTerm sort term)⟩)) :: locals

private def checkUnit (signature : Signature) (imports : Imports) (unit : Surface.ModuleUnit)
    (locals : Locals signature.scope) : Except Diagnostic (Locals signature.scope) := do
  match unit with
  | .variables names =>
    if names.isEmpty then throw (.unsupportedDeclaration "empty VARIABLE declaration")
    names.foldlM (fun ctx name => addVariable signature imports name ctx) locals
  | .definition (.operator _ (.ident name []) body) =>
    ensureFresh imports locals name
    let value ← (elabDefinition imports body locals).mapError (.inDefinition name)
    return (name, .value true value) :: locals
  | .definition (.operator _ (.ident name parameters) body) =>
    ensureFresh imports locals name
    let names ← (firstOrderParameters imports locals name parameters).mapError fun cause =>
      if parameters.length > maxParameters then
        .unsupportedDeclaration "definition with more than 8 parameters"
      else cause
    let operator := firstOrder imports names body locals
    let inferred := inferSorting locals names body
    if names.length > maxParameters then
      if let .outside := inferred then
        throw (.unsupportedDeclaration "definition with more than 8 parameters")
    (admitDefinition operator names.length inferred).mapError (.inDefinition name)
    return (name, .firstOrder operator) :: locals
  | .definition _ =>
    throw (.unsupportedDeclaration "definition other than an identifier operator")
  | .assumption .. => throw (.unsupportedDeclaration "ASSUME")
  | .constants _ => throw (.unsupportedDeclaration "CONSTANT")
  | .recursive _ => throw (.unsupportedDeclaration "RECURSIVE")
  | .instantiation .. => throw (.unsupportedDeclaration "INSTANCE")
  | .submodule _ => throw (.unsupportedDeclaration "submodule")
  | .theoremDecl _ => throw (.unsupportedDeclaration "theorem")
  | .directive _ => throw (.unsupportedDeclaration "proof directive")

private def selectOperator (locals : Locals Γ) (name : Ident) : Except Diagnostic (CheckedValue Γ) := do
  match locals.lookup name with
  | some (.value true value) => pure value
  | some (.value false _) => throw (.expectedOperator name)
  | some (.firstOrder operator) => throw (.arityMismatch name operator.arity 0)
  | none => throw (.unknownName name)

/-- Check every unit in declaration order. Only libraries both attested by the
caller and named in `EXTENDS` enter resolution. -/
def elaborate (available : List StandardModule) (signature : Signature) (source : Surface.Module) :
    Except Diagnostic (CheckedModule signature) := do
  let imports ← resolveImports available source
  let mut seen : List Ident := []
  for (name, _) in signature do
    if name ∈ seen then throw (.duplicateSort name)
    seen := name :: seen
  let locals ← source.units.foldlM (fun locals unit => checkUnit signature imports unit locals) []
  for (name, _) in signature do
    unless ((locals.lookup name).any (fun | .value false _ => true | _ => false)) do
      throw (.unexpectedSort name)
  return {
    predicate := fun name => do
      match ← Checked.expect (← (← selectOperator locals name).asScalar) .bool with
      | .state p => pure (.state p)
      | .action p => pure (.action p)
    temporalFormula := fun name => do
      match ← selectOperator locals name with
      | .temporal formula => pure formula
      | _ => throw (.expectedTemporal name) }

end Silmaril.Logic.Temporal.TLA.Elaborator
