module

public import Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Thms
import Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Thms
public import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalInvariant.Thms
import all Silmaril.Logic.Temporal.TLA.DataElab.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Collections.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Defs
public import Lean
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs
meta import Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Defs
meta import Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Defs
meta import Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalInvariant.Defs
public meta import Lean

/-! Checked denotations and safety of the original BoundedQueue fixture. -/

namespace Silmaril.Logic.Temporal.TLA.SourceAcceptance.BoundedQueue

open Resolution DataElab DataElab.Temporal Data.Tagged

private meta abbrev root : ModuleId := "fixture/BoundedQueue"
private meta abbrev unitSite (index : Nat) : Site := ⟨root, [.unit index]⟩
private meta abbrev declaration (index : Nat) : BindingId := .declared (unitSite index)
private meta abbrev messagesId : BindingId := .declared ⟨root, [.unit 0, .member 0]⟩
private meta abbrev capacityId : BindingId := .declared ⟨root, [.unit 0, .member 1]⟩
private meta abbrev queueId : BindingId := .declared ⟨root, [.unit 1, .member 0]⟩

private structure QueueSource where
  init : CheckedExpr Sequences.signature .collections
  typeOK : CheckedExpr Sequences.signature .collections
  next : Collections.CheckedAction Sequences.signature
  capacity : Form Sequences.signature .collections
  spec : Form Sequences.signature .collections
  dequeue : Predicate Sequences.signature .collections
  safety : Form Sequences.signature .collections

meta section

open Lean
open Elab.Term (TermElabM)

private def parse (path : System.FilePath) : TermElabM Surface.Module := do
  match Surface.Parser.parseModule (← IO.FS.readFile path) with
  | .ok source => return source
  | .error error => throwError "{path}: {reprStr error}"

private def declaredOperator : Surface.ModuleUnit → Option (Resolution.Name × Nat)
  | .definition (.operator .ordinary (.ident name params) _) => some (.ident name, params.length)
  | .definition (.operator .ordinary (.infix _ (.symbol name) _) _) =>
      some ((Resolution.Name.symbol .infix name).canonical, 2)
  | _ => none

private def verifyLibrary (dir : System.FilePath) : TermElabM Unit := do
  unless (← IO.getEnv "SILMARIL_TLA_SEQUENCE_REVISION") = some Sequences.revision do
    throwError "standard library revision does not match the interpretation"
  for (_, input) in Sequences.inputs do
    let .signature name [] declarations := input | throwError "unexpected library input"
    let source ← parse (dir / (name ++ ".tla"))
    unless source.name = name ∧ source.extendsModules = [] do
      throwError "unexpected header or EXTENDS in {name}"
    if name = "Sequences" then
      let some (Surface.ModuleUnit.instantiation .local instance_) := source.units[0]?
        | throwError "expected LOCAL INSTANCE Naturals in Sequences"
      unless instance_.moduleName = "Naturals" ∧ instance_.substitutions.isEmpty do
        throwError "unexpected Sequences instance"
    for entry in declarations do
      let .operator operator slots := entry | throwError "expected an operator signature"
      unless (source.units.filterMap declaredOperator).count (operator.canonical, slots.length) = 1 do
        throwError "{name}: expected one declaration of {reprStr operator} with arity {slots.length}"

private def checkedRegistry : TermElabM CheckedRegistry := do
  let some library ← IO.getEnv "SILMARIL_TLA_SEQUENCE_FIXTURES"
    | throwError "stage the pinned standard library with tla-sequence-source/check.py"
  let some fixture ← IO.getEnv "SILMARIL_TLA_QUEUE_FIXTURE"
    | throwError "stage the BoundedQueue fixture with tla-sequence-source/check.py"
  verifyLibrary library
  let source ← parse fixture
  unless source.name = "BoundedQueue" ∧ source.extendsModules = ["Naturals", "Sequences"] do
    throwError "unexpected BoundedQueue header"
  let [.constants _, .variables ["q"], .assumption none assumption, .definition _, .definition _,
       .definition _, .definition _, .definition _, .definition _,
       .theoremDecl ⟨some "QueueSafety", .expr statement, some _⟩] := source.units
    | throwError "unexpected BoundedQueue units"
  let .infix (.symbol "\\in") (.ref (.operator (.ident "Capacity")) [] [])
      (.ref (.operator (.ident "Nat")) [] []) := assumption
    | throwError "expected ASSUME Capacity \\in Nat"
  -- Keep the two original expressions and all unit addresses. The resolver
  -- admits them in the anonymous proof-free theorem expression form.
  let units := (source.units.set 2 (.theoremDecl ⟨none, .expr assumption, none⟩)).set 9
    (.theoremDecl ⟨none, .expr statement, none⟩)
  let selected := { source with units }
  let imports := [("Naturals", Sequences.naturalsId), ("Sequences", Sequences.sequencesId)]
  let inputs := (root, ModuleInput.parsed selected imports) :: Sequences.inputs
  let registry ← match resolveWith .levelSyntax inputs root with
    | .ok registry => pure registry
    | .error error => throwError "BoundedQueue resolution: {reprStr error}"
  let some checked := registry.moduleAt root | throwError "missing BoundedQueue registry entry"
  for (name, id) in [("Init", declaration 3), ("Dequeue", declaration 5), ("Next", declaration 6),
      ("TypeOK", declaration 7), ("Spec", declaration 8),
      ("Messages", messagesId), ("Capacity", capacityId), ("q", queueId)] do
    unless (checked.bindingAt (.ident name)).map (·.id) = some id do
      throwError "unexpected BoundedQueue declaration for {name}"
  return registry

deriving instance ToExpr for Resolution.Fixity
deriving instance ToExpr for Resolution.Name
deriving instance ToExpr for Step
deriving instance ToExpr for Site
deriving instance ToExpr for BindingId
deriving instance ToExpr for Surface.Junction
deriving instance ToExpr for Surface.Quantifier
deriving instance ToExpr for BinderMap
deriving instance ToExpr for BinderPattern
deriving instance ToExpr for Bounded
deriving instance ToExpr for Logic
deriving instance ToExpr for Surface.ActionBracket

private partial def quoteTerm (term : Term Sequences.signature .collections) : TermElabM Lean.Expr := do
  let signature := mkConst ``Sequences.signature
  let ctor := fun name => mkApp2 (mkConst name) signature (mkConst ``Fragment.collections)
  let type := ctor ``DataElab.Term
  let node := fun name args => mkAppN (ctor name) args
  let list := fun args => do Meta.mkListLit type (← args.mapM quoteTerm)
  let enabled ← Meta.mkEqRefl (mkConst ``Fragment.collections)
  match term with
  | .rigid id => return node ``Term.rigid #[toExpr id]
  | .flexible id => return node ``Term.flexible #[toExpr id]
  | .witness slot => return node ``Term.witness #[toExpr slot]
  | .prime site operand => return node ``Term.prime #[toExpr site, ← quoteTerm operand]
  | .eq negated left right =>
    return node ``Term.eq #[toExpr negated, ← quoteTerm left, ← quoteTerm right]
  | .mem negated element set =>
    return node ``Term.mem #[toExpr negated, ← quoteTerm element, ← quoteTerm set]
  | .junction kind args => return node ``Term.junction #[toExpr kind, ← list args]
  | .bounded _ kind groups body =>
    let groupType := mkApp2 (mkConst ``Prod [0, 0])
      (mkApp (mkConst ``List [0]) (mkConst ``BinderPattern)) type
    let entries ← groups.mapM fun (patterns, bound) => do
      Meta.mkAppM ``Prod.mk #[toExpr patterns, ← quoteTerm bound]
    return node ``Term.bounded #[enabled, toExpr kind, ← Meta.mkListLit groupType entries,
      ← quoteTerm body]
  | .tuple _ args => return node ``Term.tuple #[enabled, ← list args]
  | .external id arity _ args =>
    let .declared site := id | throwError "unexpected external ID: {reprStr id}"
    let library ←
      if site.moduleId = Sequences.sequencesId then pure (mkConst ``Sequences.sequencesId)
      else if site.moduleId = Sequences.naturalsId then pure (mkConst ``Sequences.naturalsId)
      else throwError "unexpected external module: {site.moduleId}"
    let key := mkApp (mkConst ``BindingId.declared)
      (mkApp2 (mkConst ``Site.mk) library (toExpr site.path))
    let admitted ← Meta.mkEqRefl (toExpr (some arity))
    return node ``Term.external #[key, toExpr arity, admitted, ← list args]
  | other => throwError "unexpected expanded BoundedQueue term: {reprStr other}"

private def quoteChecked (expression : CheckedExpr Sequences.signature .collections) :
    TermElabM Lean.Expr :=
  return mkApp4 (mkConst ``CheckedExpr.mk) (mkConst ``Sequences.signature)
    (mkConst ``Fragment.collections) (← quoteTerm expression.term) (← Meta.mkEqRefl (toExpr true))

private def quoteScoped (e : ScopedExpr Sequences.signature .collections) : TermElabM Lean.Expr := do
  Meta.mkAppM ``ScopedExpr.mk #[← quoteTerm e.term, toExpr e.slots, ← Meta.mkEqRefl (toExpr true)]

private def quoteObservation (obs : Observation Sequences.signature .collections) :
    TermElabM Lean.Expr := do
  let type := mkApp2 (mkConst ``ScopedExpr) (mkConst ``Sequences.signature) (mkConst ``Fragment.collections)
  Meta.mkListLit type (← obs.mapM quoteScoped)

private partial def quotePredicate : Predicate Sequences.signature .collections → TermElabM Lean.Expr
  | .data e => do Meta.mkAppM ``Predicate.data #[← quoteScoped e]
  | .junction kind items => do
    let type := mkApp2 (mkConst ``Predicate) (mkConst ``Sequences.signature) (mkConst ``Fragment.collections)
    let items ← Meta.mkListLit type (← items.mapM quotePredicate)
    Meta.mkAppM ``Predicate.junction #[toExpr kind, items]
  | .binary op p q => do
    Meta.mkAppM ``Predicate.binary #[toExpr op, ← quotePredicate p, ← quotePredicate q]
  | .bracket kind p obs => do
    Meta.mkAppM ``Predicate.bracket #[toExpr kind, ← quotePredicate p, ← quoteObservation obs]
  | _ => throwError "unexpected BoundedQueue predicate"

private partial def quoteForm : Form Sequences.signature .collections → TermElabM Lean.Expr
  | .state p => do Meta.mkAppM ``Form.state #[← quotePredicate p]
  | .binary .implies p q => do
    Meta.mkAppM ``Form.binary #[mkConst ``Logic.implies, ← quoteForm p, ← quoteForm q]
  | .junction kind items => do
    let type := mkApp2 (mkConst ``Form) (mkConst ``Sequences.signature) (mkConst ``Fragment.collections)
    let items ← Meta.mkListLit type (← items.mapM quoteForm)
    Meta.mkAppM ``Form.junction #[toExpr kind, items]
  | .always p => do Meta.mkAppM ``Form.always #[← quoteForm p]
  | .alwaysBracket p obs => do Meta.mkAppM ``Form.alwaysBracket #[← quotePredicate p, ← quoteObservation obs]
  | .fairness .weak p obs => do
    Meta.mkAppM ``Form.fairness #[mkConst ``Surface.Fairness.weak, ← quotePredicate p, ← quoteObservation obs]
  | _ => throwError "unexpected BoundedQueue temporal formula"

private def lowerOrThrow {α : Type} {δ : Type} [Repr δ] (name : String) :
    Except δ α → TermElabM α
  | .ok value => pure value
  | .error diagnostic => throwError "{name} lowering: {reprStr diagnostic}"

private def emitQueue : TermElabM Lean.Expr := do
  let registry ← checkedRegistry
  let state := Collections.lowerState registry Sequences.levels Sequences.signature 16
  let action := Collections.lowerAction registry Sequences.levels Sequences.signature 16
  let init ← lowerOrThrow "Init" (state (declaration 3))
  let typeOK ← lowerOrThrow "TypeOK" (state (declaration 7))
  let next ← lowerOrThrow "Next" (action (declaration 6))
  let next ← Meta.mkAppM ``Collections.CheckedAction.mk #[← quoteChecked next.expression]
  let statement := fun site =>
    Temporal.lowerStatement registry Sequences.levels Sequences.signature 24 site .collections
  let capacity ← lowerOrThrow "Capacity assumption" (statement (unitSite 2))
  let spec ← lowerOrThrow "Spec"
    (Temporal.lowerFormula registry Sequences.levels Sequences.signature 24 (declaration 8) .collections)
  let dequeue ← lowerOrThrow "Dequeue"
    (Temporal.lowerAction registry Sequences.levels Sequences.signature 24 (declaration 5) .collections)
  let safety ← lowerOrThrow "QueueSafety" (statement (unitSite 9))
  let .error (.expectedStatement _) := statement (unitSite 8)
    | throwError "expected statement selection to reject the Spec definition site"
  logInfo "Pinned BoundedQueue: lowered Init, Next, TypeOK, Dequeue, Spec and the original assumption and theorem expressions"
  Meta.mkAppM ``QueueSource.mk #[← quoteChecked init, ← quoteChecked typeOK, next,
    ← quoteForm capacity.form, ← quoteForm spec.form, ← quotePredicate dequeue.predicate,
    ← quoteForm safety.form]

end

private noncomputable def lowered : QueueSource := by_elab emitQueue

open DataElab.Tagged (Policy CollectionPolicy)

private abbrev V := Value.{0}

private structure Profile where
  tagged : Policy.{0}
  invalidCollection : CollectionPolicy.{0}
  invalidSequence : SequencePolicy.{0}

private noncomputable def Profile.holds (profile : Profile)
    (expr : CheckedExpr Sequences.signature .collections) (env : Valuation V) : Prop :=
  profile.tagged.booleans.holds (expr.eval
    (profile.tagged.collectionOperations profile.invalidCollection) profile.tagged.booleans
    (Sequences.external profile.tagged profile.invalidSequence) env)

private noncomputable def Profile.step (profile : Profile) (env : Endpoints.EndpointValuation V) : Prop :=
  profile.tagged.booleans.holds (lowered.next.eval
    (profile.tagged.collectionOperations profile.invalidCollection) profile.tagged.booleans
    (Sequences.external profile.tagged profile.invalidSequence) env)

private theorem init_iff (profile : Profile) (env : Valuation V) :
    profile.holds lowered.init env ↔ env.flexible queueId = Value.tuple [] := by
  exact Booleans.holds_ofProp profile.tagged.booleans _

private theorem isBoolean_ofProp (B : Booleans V) (p : Prop) :
    B.IsBoolean (B.ofProp p) := by
  classical
  by_cases h : p <;> simp [Booleans.IsBoolean, h]

private theorem true_eq_ofProp (B : Booleans V) (p : Prop) :
    B.trueValue = B.ofProp p ↔ p := by
  classical
  have different : B.trueValue ≠ B.falseValue := fun eq => B.not_holds_false (eq ▸ B.holds_true)
  by_cases h : p <;> simp [h, different]

private theorem false_eq_ofProp (B : Booleans V) (p : Prop) :
    B.falseValue = B.ofProp p ↔ ¬ p := by
  classical
  have different : B.falseValue ≠ B.trueValue := fun eq => B.not_holds_false (eq ▸ B.holds_true)
  by_cases h : p <;> simp [h, different]

open Classical in
private theorem junction_and (B : Booleans V) (p q : Prop) :
    (if B.falseValue ∈ [B.ofProp p, B.ofProp q] then B.falseValue
     else if ∀ v ∈ [B.ofProp p, B.ofProp q], B.IsBoolean v then B.trueValue
     else B.invalid (.junction .conjunction) [B.ofProp p, B.ofProp q]) = B.ofProp (p ∧ q) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, false_eq_ofProp, forall_eq_or_imp,
    forall_eq, isBoolean_ofProp, and_true, ite_true]
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

open Classical in
private theorem junction_or (B : Booleans V) (p q : Prop) :
    (if B.trueValue ∈ [B.ofProp p, B.ofProp q] then B.trueValue
     else if ∀ v ∈ [B.ofProp p, B.ofProp q], B.IsBoolean v then B.falseValue
     else B.invalid (.junction .disjunction) [B.ofProp p, B.ofProp q]) = B.ofProp (p ∨ q) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, true_eq_ofProp, forall_eq_or_imp,
    forall_eq, isBoolean_ofProp, and_true, ite_true]
  by_cases h : p ∨ q <;> simp [h]

private theorem seqSelected :
    Sequences.operatorAt (.declared ⟨Sequences.sequencesId, [.member 0]⟩) = some (.inr .seq) := by rfl

private theorem lenSelected :
    Sequences.operatorAt (.declared ⟨Sequences.sequencesId, [.member 1]⟩) = some (.inr .len) := by rfl

private theorem leSelected :
    Sequences.operatorAt (.declared ⟨Sequences.naturalsId, [.member 2]⟩) = some (.inl .le) := by rfl

private theorem typeOK_iff (profile : Profile) (env : Valuation V) (alphabet : SetData.{0})
    (capacity : Nat) (xs : List V)
    (messages : env.rigid messagesId = Value.set alphabet)
    (bound : env.rigid capacityId = Value.integer capacity)
    (queue : env.flexible queueId = Value.tuple xs) :
    profile.holds lowered.typeOK env ↔
      (∀ m ∈ xs, alphabet.mem m) ∧ xs.length ≤ capacity := by
  classical
  simp only [Profile.holds, lowered, CheckedExpr.eval, Term.eval, Term.evalList,
    Bool.false_eq_true, ite_false]
  simp only [Sequences.external_apply profile.tagged profile.invalidSequence (arity := 1)
      seqSelected (by rfl),
    Sequences.external_apply profile.tagged profile.invalidSequence (arity := 1)
      lenSelected (by rfl),
    Sequences.external_apply profile.tagged profile.invalidSequence (arity := 2)
      leSelected (by rfl)]
  rw [queue, messages, bound]
  simp only [Operations.base, DataElab.Tagged.Policy.collectionOperations, DataElab.Tagged.Policy.mem_value,
    Sequences.seq_apply, Sequences.len_apply, Sequences.numeric_apply,
    DataElab.Tagged.Policy.le_apply, Value.seq_set, Value.mem_set, SetData.tuple_mem_sequences,
    Value.len_tuple, Value.le_integer, Int.ofNat_le]
  rw [← DataElab.Tagged.Policy.ofProp_eq profile.tagged]
  rw [junction_and, Booleans.holds_ofProp]

private theorem ltSelected :
    Sequences.operatorAt (.declared ⟨Sequences.naturalsId, [.member 1]⟩) = some (.inl .lt) := by rfl

private theorem appendSelected :
    Sequences.operatorAt (.declared ⟨Sequences.sequencesId, [.member 2]⟩) = some (.inr .append) := by rfl

private theorem tailSelected :
    Sequences.operatorAt (.declared ⟨Sequences.sequencesId, [.member 4]⟩) = some (.inr .tail) := by rfl

private theorem lt_of_integers (policy : Policy.{0}) (a b : Int) :
    Value.lt policy.numeric (.integer a) (.integer b) = policy.booleans.ofProp (a < b) := by
  simp only [Value.lt, Value.le_integer, Value.isTrue_ofProp, ne_eq, Value.integer_injective.eq_iff]
  rw [← lt_iff_le_and_ne, DataElab.Tagged.Policy.ofProp_eq]

/-- The original disjunction selects an admitted enqueue with a message
witness, or a guarded dequeue. Both branches read the prime at the target. -/
private theorem next_iff (profile : Profile) (env : Endpoints.EndpointValuation V)
    (alphabet : SetData.{0}) (capacity : Nat) (xs : List V)
    (messages : env.rigid messagesId = Value.set alphabet)
    (bound : env.rigid capacityId = Value.integer capacity)
    (queue : env.source queueId = Value.tuple xs) :
    profile.step env ↔
      (∃ m, alphabet.mem m ∧ xs.length < capacity ∧ env.target queueId = Value.tuple (xs ++ [m])) ∨
      (∃ m rest, xs = m :: rest ∧ env.target queueId = Value.tuple rest) := by
  classical
  simp only [Profile.step, lowered, Collections.CheckedAction.eval, Term.eval, Term.evalList,
    Term.evalBounds, Bool.false_eq_true, ite_false, ite_true, Bounded.axes, List.flatMap_cons,
    List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil, Bounded.quantify, BinderPattern.bind]
  simp only [Sequences.external_apply profile.tagged profile.invalidSequence (arity := 2)
      ltSelected (by rfl),
    Sequences.external_apply profile.tagged profile.invalidSequence (arity := 1)
      lenSelected (by rfl),
    Sequences.external_apply profile.tagged profile.invalidSequence (arity := 2)
      appendSelected (by rfl),
    Sequences.external_apply profile.tagged profile.invalidSequence (arity := 1)
      tailSelected (by rfl)]
  rw [queue, messages, bound]
  simp only [Sequences.numeric_apply, DataElab.Tagged.Policy.lt_apply, Sequences.len_apply,
    Sequences.append_apply, Sequences.tail_apply, Value.len_tuple, Value.append_tuple, lt_of_integers,
    Int.ofNat_lt, Operations.collection, cast_eq, DataElab.Tagged.Policy.collectionOperations,
    DataElab.Tagged.Policy.mem_value, Value.mem_set, Option.some.injEq,
    Value.tuple_injective.eq_iff, junction_and, junction_or, Booleans.holds_ofProp]
  cases xs <;> simp [queueId, root, withWitness]

private def QueueInvariant (alphabet : SetData.{0}) (capacity : Nat) (queue : V) : Prop :=
  ∃ xs : List V, queue = Value.tuple xs ∧ (∀ m ∈ xs, alphabet.mem m) ∧ xs.length ≤ capacity

private theorem init_establishes (profile : Profile) (env : Valuation V)
    (alphabet : SetData.{0}) (capacity : Nat) (init : profile.holds lowered.init env) :
    QueueInvariant alphabet capacity (env.flexible queueId) :=
  ⟨[], (init_iff profile env).mp init, by simp, Nat.zero_le _⟩

private theorem next_preserves (profile : Profile) (env : Endpoints.EndpointValuation V)
    (alphabet : SetData.{0}) (capacity : Nat)
    (messages : env.rigid messagesId = Value.set alphabet)
    (bound : env.rigid capacityId = Value.integer capacity)
    (source : QueueInvariant alphabet capacity (env.source queueId))
    (step : profile.step env ∨ env.target queueId = env.source queueId) :
    QueueInvariant alphabet capacity (env.target queueId) := by
  rcases step with action | same
  · obtain ⟨xs, queue, contents, size⟩ := source
    rcases (next_iff profile env alphabet capacity xs messages bound queue).mp action with
      ⟨m, member, room, target⟩ | ⟨m, rest, rfl, target⟩
    · refine ⟨xs ++ [m], target, ?_, by simpa using Nat.succ_le_of_lt room⟩
      intro x hx
      rcases List.mem_append.mp hx with old | new
      · exact contents x old
      · simpa [List.mem_singleton.mp new] using member
    · exact ⟨rest, target, fun x hx => contents x (List.mem_cons_of_mem _ hx), by
        simp only [List.length_cons] at size
        omega⟩
  · exact same ▸ source

private theorem invariant_typeOK (profile : Profile) (env : Valuation V)
    (alphabet : SetData.{0}) (capacity : Nat)
    (messages : env.rigid messagesId = Value.set alphabet)
    (bound : env.rigid capacityId = Value.integer capacity)
    (invariant : QueueInvariant alphabet capacity (env.flexible queueId)) :
    profile.holds lowered.typeOK env := by
  obtain ⟨xs, queue, contents, size⟩ := invariant
  exact (typeOK_iff profile env alphabet capacity xs messages bound queue).mpr ⟨contents, size⟩

private abbrev QueueState := State V

private noncomputable def Profile.interpretation (profile : Profile) :
    Interpretation V Sequences.signature .collections :=
  ⟨profile.tagged.collectionOperations profile.invalidCollection, profile.tagged.booleans,
    Sequences.external profile.tagged profile.invalidSequence⟩

private noncomputable def initial (profile : Profile) (ρ : RigidEnv V) : StatePred QueueState :=
  fun s => profile.holds lowered.init ⟨ρ, s⟩

private noncomputable def typeOK (profile : Profile) (ρ : RigidEnv V) : StatePred QueueState :=
  fun s => profile.holds lowered.typeOK ⟨ρ, s⟩

private noncomputable def next (profile : Profile) (ρ : RigidEnv V) : Action QueueState :=
  fun s t => profile.step ⟨ρ, s, t⟩

private noncomputable def observeQueue (s : QueueState) : List V := [s queueId]

/-- The parsed square bracket and weak fairness both observe only q. The
initial and next predicates agree definitionally with the collection equations. -/
private theorem spec_denotation (profile : Profile) (ρ : RigidEnv V) :
    lowered.spec.toFormula profile.interpretation ρ =
      Formula.spec (initial profile ρ) (next profile ρ) observeQueue
        (.conj (.weakFair (lowered.dequeue.toAction profile.interpretation ρ) observeQueue)
          (.state fun _ => True)) := by
  rfl

private theorem safety_denotation (profile : Profile) (ρ : RigidEnv V) :
    lowered.safety.toFormula profile.interpretation ρ =
      (lowered.spec.toFormula profile.interpretation ρ).imp (.always (.state (typeOK profile ρ))) := by
  rfl

private theorem natSelected :
    Sequences.operatorAt (.declared ⟨Sequences.naturalsId, [.member 0]⟩) =
      some (.inl .naturals) := by rfl

/-- The source assumption gives exactly the model's tagged natural capacity. -/
private theorem capacity_iff (profile : Profile) (ρ : RigidEnv V) (σ : Behavior QueueState) :
    (lowered.capacity.toFormula profile.interpretation ρ).Sat σ ↔
      ∃ capacity : Nat, Value.integer capacity = ρ capacityId := by
  change profile.tagged.booleans.holds (profile.tagged.booleans.ofProp
    ((profile.tagged.collectionOperations profile.invalidCollection).mem (ρ capacityId)
      ((Sequences.external profile.tagged profile.invalidSequence
        (.declared ⟨Sequences.naturalsId, [.member 0]⟩) 0 (by rfl)).apply []))) ↔ _
  rw [Sequences.external_apply profile.tagged profile.invalidSequence natSelected (by rfl)]
  simp only [Booleans.holds_ofProp, Sequences.numeric_apply, Policy.naturals_apply,
    Policy.collectionOperations, Policy.mem_value, Value.mem_set, SetData.mem_naturals]

private theorem spec_entails_typeOK (profile : Profile) (ρ : RigidEnv V)
    (alphabet : SetData.{0}) (capacity : Nat)
    (messages : ρ messagesId = Value.set alphabet) (bound : ρ capacityId = Value.integer capacity) :
    (lowered.spec.toFormula profile.interpretation ρ).Entails (.always (.state (typeOK profile ρ))) := by
  rw [spec_denotation]
  have establish (s : QueueState) (init : initial profile ρ s) :
      QueueInvariant alphabet capacity (s queueId) :=
    init_establishes profile ⟨ρ, s⟩ alphabet capacity init
  have preserve (s t : QueueState) (inv : QueueInvariant alphabet capacity (s queueId))
      (step : (next profile ρ).bracket observeQueue s t) :
      QueueInvariant alphabet capacity (t queueId) := by
    apply next_preserves profile ⟨ρ, s, t⟩ alphabet capacity messages bound inv
    simpa only [Action.bracket, Action.unchanged, Action.prime, Action.current, observeQueue, next,
      List.cons.injEq, and_true] using step
  have invariant := Formula.spec_invariant
    (.conj (.weakFair (lowered.dequeue.toAction profile.interpretation ρ) observeQueue)
      (.state fun _ => True)) establish preserve
  intro σ spec time fromStart
  exact invariant_typeOK profile ⟨ρ, σ time⟩ alphabet capacity messages bound
    (invariant σ spec time fromStart)

/-- Satisfaction of the lowered QueueSafety statement under the lowered
Capacity assumption and the set interpretation of Messages. -/
private theorem queueSafety (profile : Profile) (ρ : RigidEnv V) (alphabet : SetData.{0})
    (messages : ρ messagesId = Value.set alphabet) (σ : Behavior QueueState)
    (capacityAssumption : (lowered.capacity.toFormula profile.interpretation ρ).Sat σ) :
    (lowered.safety.toFormula profile.interpretation ρ).Sat σ := by
  obtain ⟨capacity, bound⟩ := (capacity_iff profile ρ σ).mp capacityAssumption
  rw [safety_denotation]
  exact (Formula.holds_imp _ _ _ _).mpr
    (spec_entails_typeOK profile ρ alphabet capacity messages bound.symm σ)

private theorem zero_based_graph (invalid : SequencePolicy.{0}) (x : V) :
    let g := Graph.ofFn (SetData.intRange 0 1) (fun _ => x)
    let s := Value.function g
    s.len invalid = invalid .len [s] ∧ s.head invalid = x := by
  intro g s
  have zeroKey : g.domain.mem (.integer 0) := by
    simp [g, SetData.integer_mem_intRange]
  refine ⟨Value.len_nonsequence invalid (Value.asSequence_eq_none.mpr ?_), ?_⟩
  · rintro ⟨h, same, n, shape⟩
    have sameGraph : h = g := Value.function_injective same
    rw [← sameGraph, shape, SetData.integer_mem_intRange] at zeroKey
    omega
  · exact Value.head_function invalid (Graph.relates_ofFn.mpr
      ⟨(SetData.integer_mem_intRange 0 1 1).mpr (by decide), rfl⟩)

private theorem singleton_every_length (x : V) (n : Nat) :
    (SetData.enum [x]).sequences.mem (Value.tuple (List.replicate n x)) := by
  rw [SetData.tuple_mem_sequences]
  intro m hm
  simpa using (List.eq_of_mem_replicate hm)

example : Sequences.signature (.declared ⟨"Sequences", [.member 0]⟩) = none := by rfl

open Lean in
run_cmd do
  let declarations := [``Graph.tuple_of_domain, ``SetData.mem_sequences,
    ``SetData.mem_sequences_iff_tuple, ``Value.asSequence_eq_none, ``Value.seq_set,
    ``Value.len_tuple, ``Value.append_tuple, ``Value.head_cons, ``Value.tail_cons,
    ``Value.head_empty, ``Value.tail_empty, ``Sequences.external_apply,
    ``init_iff, ``typeOK_iff, ``next_iff, ``init_establishes, ``next_preserves,
    ``invariant_typeOK, ``spec_denotation, ``safety_denotation, ``capacity_iff,
    ``spec_entails_typeOK, ``queueSafety, ``zero_based_graph, ``singleton_every_length]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ allowed) do
      throwError "unexpected axioms for {name}: {axioms}"
  logInfo m!"Axiom audit passed for {declarations.length} sequence and queue theorems"

/-! ## The original QueueSafety proof tree

The sections above strip the proof and characterize the statement by hand.
Here `TemporalInvariant.extract` reads the original tree: `<1>1. Init => TypeOK`
(`OBVIOUS`), `<1>2. TypeOK /\ [Next]_q => TypeOK'` (`PROOF OMITTED`) and
`<1>3. QED BY <1>1, <1>2 DEF Spec`. The projection appends both assertions as
units 10 and 11 and keeps units 0–9. The statement and both steps are lowered
from that registry and quoted; the kernel checks one shared decomposition.

The intact tree keeps its `OMITTED` leaf: it has a decomposition but no
certificate, and `original_of_preservation` states exactly that leaf's
obligation as the remaining premise. The proof-complete variant replaces only
that leaf with `BY DEF TypeOK, Next, Enqueue, Dequeue`. The certificate for it
gets Lean evidence for its two admitted leaves from the queue facts above, not
from `queueSafety`, and the generic invariant rule gives the statement. -/

open ProofFrontEnd.TemporalInvariant in
private structure ProofSource where
  leaves : List (String × Leaf)
  statement : Form Sequences.signature .collections
  initialStep : Form Sequences.signature .collections
  preserveStep : Predicate Sequences.signature .collections
  init : Predicate Sequences.signature .collections
  invariant : Predicate Sequences.signature .collections
  next : Predicate Sequences.signature .collections
  observation : Observation Sequences.signature .collections
  live : List (Form Sequences.signature .collections)
  primed : Predicate Sequences.signature .collections

private inductive TreeSource where
  | original
  | variant

meta section

open Lean
open Elab.Term (TermElabM)
open ProofFrontEnd.TemporalInvariant

deriving instance ToExpr for Leaf

/-- Replace the single occurrence of `old`. -/
private def editOnce (text old new : String) : TermElabM String := do
  let [before, after] := text.splitOn old | throwError "expected one occurrence of {repr old}"
  return before ++ new ++ after

private def originalText : TermElabM String := do
  let some fixture ← IO.getEnv "SILMARIL_TLA_QUEUE_FIXTURE"
    | throwError "stage the BoundedQueue fixture with tla-sequence-source/check.py"
  IO.FS.readFile fixture

/-- The proof-complete variant differs from the pinned bytes only in `<1>2`'s leaf. -/
private def variantText : TermElabM String := do
  editOnce (← originalText) "  PROOF OMITTED\n" "  BY DEF TypeOK, Next, Enqueue, Dequeue\n"

private def parseText (text : String) : TermElabM Surface.Module := do
  match Surface.Parser.parseModule text with
  | .ok source => return source
  | .error error => throwError "BoundedQueue variant: {reprStr error}"

private def extractText (text : String) : TermElabM (Except ProofFrontEnd.TemporalInvariant.Diagnostic Plan) :=
  return extract (← parseText text) "QueueSafety"

/-- Resolve the projected module: the original units at their indices, with the
assumption in the resolver's anonymous theorem form as above, and the two
step assertions at units 10 and 11. -/
private def proofRegistry (text : String) (preservation : Option Surface.Expr) :
    TermElabM (Plan × CheckedRegistry) := do
  let some library ← IO.getEnv "SILMARIL_TLA_SEQUENCE_FIXTURES"
    | throwError "stage the pinned standard library with tla-sequence-source/check.py"
  verifyLibrary library
  let source ← parseText text
  let plan ← match extract source "QueueSafety" with
    | .ok plan => pure plan
    | .error error => throwError "QueueSafety extraction: {reprStr error}"
  unless plan.theoremUnit = 9 ∧ plan.specUnit = 8 ∧ plan.initial.unit = 10 ∧ plan.preserve.unit = 11 ∧
      plan.initial.label = "1" ∧ plan.preserve.label = "2" ∧ plan.qedLabel = "3" ∧
      plan.init = "Init" ∧ plan.invariant = "TypeOK" ∧ plan.next = "Next" ∧
      plan.subscript = ["q"] ∧ plan.live = 1 do
    throwError "unexpected QueueSafety plan: {reprStr plan}"
  -- A lowering control substitutes another assertion without the name checks.
  let plan := match preservation with
    | some assertion => { plan with preserve := { plan.preserve with assertion } }
    | none => plan
  let projected := plan.project source
  let some (Surface.ModuleUnit.assumption none assumption) := projected.units[2]? | throwError "expected the ASSUME unit"
  let selected := { projected with units := projected.units.set 2 (.theoremDecl ⟨none, .expr assumption, none⟩) }
  let imports := [("Naturals", Sequences.naturalsId), ("Sequences", Sequences.sequencesId)]
  let inputs := (root, ModuleInput.parsed selected imports) :: Sequences.inputs
  let registry ← match resolveWith .levelSyntax inputs root with
    | .ok registry => pure registry
    | .error error => throwError "projected BoundedQueue resolution: {reprStr error}"
  let some checked := registry.moduleAt root | throwError "missing projected registry entry"
  for (name, id) in [("Init", declaration 3), ("Next", declaration 6), ("TypeOK", declaration 7),
      ("Spec", declaration 8), ("q", queueId)] do
    unless (checked.bindingAt (.ident name)).map (·.id) = some id do
      throwError "unexpected projected declaration for {name}"
  return (plan, registry)

/-- Lower the statement and both projected step assertions and compare their
shared parts. A difference is returned; anything else unexpected throws. -/
private def lowerTree (text : String) (preservation : Option Surface.Expr := none) :
    TermElabM (Except String Lean.Expr) := do
  let (plan, registry) ← proofRegistry text preservation
  let statement := fun site =>
    Temporal.lowerStatement registry Sequences.levels Sequences.signature 24 site .collections
  let theorem_ ← lowerOrThrow "QueueSafety statement" (statement (unitSite plan.theoremUnit))
  let initial ← lowerOrThrow "<1>1 assertion" (statement (unitSite plan.initial.unit))
  let preserve ← lowerOrThrow "<1>2 assertion"
    (Temporal.lowerActionStatement registry Sequences.levels Sequences.signature 24
      (unitSite plan.preserve.unit) .collections)
  -- Executable decomposition; the kernel rechecks each equation by `rfl` below.
  let .binary .implies (.junction .conjunction (.state init :: .alwaysBracket next observation :: live))
      (.always (.state invariant)) := theorem_.form
    | throwError "QueueSafety does not lower to Spec => []Inv"
  let .state (.binary .implies initialInit initialInvariant) := initial.form
    | throwError "<1>1 does not lower to Init => Inv"
  let .binary .implies (.binary .and preserveInvariant (.bracket .square preserveNext preserveObservation))
      primed := preserve.predicate
    | throwError "<1>2 does not lower to Inv /\\ [Next]_v => Inv'"
  let q := quotePredicate
  for (label, left, right) in [("<1>1 Init", ← q initialInit, ← q init),
      ("<1>1 TypeOK", ← q initialInvariant, ← q invariant),
      ("<1>2 TypeOK", ← q preserveInvariant, ← q invariant),
      ("<1>2 Next", ← q preserveNext, ← q next),
      ("<1>2 subscript", ← quoteObservation preserveObservation, ← quoteObservation observation)] do
    unless left == right do return .error label
  let formType := mkApp2 (mkConst ``Form) (mkConst ``Sequences.signature) (mkConst ``Fragment.collections)
  logInfo m!"QueueSafety {plan.theoremUnit}: extracted <1>{plan.initial.label}, <1>{plan.preserve.label} and QED <1>{plan.qedLabel}; unresolved leaves {plan.unresolved}"
  return .ok (← Meta.mkAppM ``ProofSource.mk #[toExpr plan.leaves, ← quoteForm theorem_.form,
    ← quoteForm initial.form, ← q preserve.predicate, ← q init, ← q invariant, ← q next,
    ← quoteObservation observation, ← Meta.mkListLit formType (← live.mapM quoteForm), ← q primed])

private def emitProof (tree : TreeSource) : TermElabM Lean.Expr := do
  let text ← match tree with
    | .original => originalText
    | .variant => variantText
  match ← lowerTree text with
  | .ok source => return source
  | .error label => throwError "{label} differs from the lowered statement"

/-- The second assertion of an edited tree, lowered in place of `<1>2` without
the extractor's name checks. The lowered comparison must catch each change. -/
private def preservationAssertion (text : String) : TermElabM Surface.Expr := do
  let source ← parseText text
  let some (Surface.ModuleUnit.theoremDecl ⟨_, _, some (.steps steps _ _)⟩) := source.units[9]?
    | throwError "expected the QueueSafety proof"
  let some (Surface.ProofStep.mk _ (.assert (.expr assertion) _)) := steps[1]? | throwError "expected <1>2"
  return assertion

private def loweringControls : List (String × String × String) := [
  ("[Next]_q => TypeOK'", "[Next]_Capacity => TypeOK'", "<1>2 subscript"),
  ("[Next]_q => TypeOK'", "[Dequeue]_q => TypeOK'", "<1>2 Next"),
  ("<1>2. TypeOK /\\", "<1>2. Init /\\", "<1>2 TypeOK")]

/-- Source edits of the pinned tree and the extraction verdict each must get. -/
private def treeControls : List (String × List (String × String) × (Except ProofFrontEnd.TemporalInvariant.Diagnostic Plan → Bool)) := [
  ("missing preservation step",
    [("<1>2. TypeOK /\\ [Next]_q => TypeOK'\n  PROOF OMITTED\n", ""), ("BY <1>1, <1>2 DEF", "BY <1>1 DEF")],
    fun | .error .missingPreservationStep => true | _ => false),
  ("missing initial step",
    [("<1>1. Init => TypeOK\n  OBVIOUS\n", ""), ("BY <1>1, <1>2 DEF", "BY <1>2 DEF")],
    fun | .error .missingInitialStep => true | _ => false),
  ("unprimed preservation",
    [("[Next]_q => TypeOK'", "[Next]_q => TypeOK")],
    fun | .error (.preservationShape "2") => true | _ => false),
  ("preservation of another action",
    [("[Next]_q => TypeOK'", "[Dequeue]_q => TypeOK'")],
    fun | .error (.actionMismatch "2" "Next" "Dequeue") => true | _ => false),
  ("preservation under another subscript",
    [("[Next]_q => TypeOK'", "[Next]_Capacity => TypeOK'")],
    fun | .error (.subscriptMismatch "2" ["q"] ["Capacity"]) => true | _ => false),
  ("preservation from another predicate",
    [("<1>2. TypeOK /\\", "<1>2. Init /\\")],
    fun | .error (.invariantMismatch "2") => true | _ => false),
  ("preservation of another primed predicate",
    [("[Next]_q => TypeOK'", "[Next]_q => Init'")],
    fun | .error (.invariantMismatch "2") => true | _ => false),
  ("wrong initial predicate",
    [("<1>1. Init => TypeOK", "<1>1. TypeOK => TypeOK")],
    fun | .error (.initialMismatch "1") => true | _ => false),
  ("QED without DEF Spec",
    [("BY <1>1, <1>2 DEF Spec", "BY <1>1, <1>2")],
    fun | .error (.qedDefinition "Spec") => true | _ => false),
  ("QED without the preservation step",
    [("BY <1>1, <1>2 DEF Spec", "BY <1>1 DEF Spec")],
    fun | .error (.qedCitation ["<1>2"]) => true | _ => false),
  ("QED by OBVIOUS",
    [("BY <1>1, <1>2 DEF Spec", "OBVIOUS")],
    fun | .error (.qedCitation ["<1>1", "<1>2"]) => true | _ => false),
  ("duplicated initial step",
    [("<1>2. TypeOK", "<1>4. Init => TypeOK\n  OBVIOUS\n<1>2. TypeOK")],
    fun | .error (.extraStep "4") => true | _ => false),
  ("nested proof of preservation",
    [("  PROOF OMITTED\n", "  <2>1. QED OBVIOUS\n")],
    fun | .ok plan => plan.unresolved = ["2"] && plan.preserve.leaf == .structured | _ => false),
  ("swapped steps",
    [("<1>1. Init => TypeOK\n  OBVIOUS\n", ""), ("<1>3. QED", "<1>1. Init => TypeOK\n  OBVIOUS\n<1>3. QED")],
    fun | .ok plan => plan.unresolved = ["2"] && plan.leaves.map Prod.fst = ["2", "1"] | _ => false),
  ("proof-complete by OBVIOUS",
    [("  PROOF OMITTED\n", "  OBVIOUS\n")],
    fun | .ok plan => plan.unresolved = [] | _ => false)]

end

run_cmd Lean.Elab.Command.liftTermElabM do
  let original ← originalText
  let .ok plan ← extractText original | throwError "the pinned QueueSafety tree must extract"
  unless plan.unresolved = ["2"] ∧ plan.leaves = [("1", .obvious), ("2", .omitted)] ∧
      plan.qed = .byFacts false ["<1>1", "<1>2"] ["Spec"] do
    throwError "unexpected pinned leaves: {reprStr plan.leaves}"
  let .ok variant ← extractText (← variantText) | throwError "the variant must extract"
  unless variant.unresolved = [] ∧
      variant.leaves = [("1", .obvious), ("2", .byFacts false [] ["TypeOK", "Next", "Enqueue", "Dequeue"])] do
    throwError "unexpected variant leaves: {reprStr variant.leaves}"
  for (name, edits, expected) in treeControls do
    let mut text := original
    for (old, new) in edits do
      text ← editOnce text old new
    let verdict ← extractText text
    unless expected verdict do
      throwError "tree control {name}: {match verdict with | .ok plan => reprStr plan.leaves | .error e => reprStr e}"
  for (old, new, expected) in loweringControls do
    let edited ← editOnce original old new
    match ← lowerTree original (some (← preservationAssertion edited)) with
    | .error label => unless label = expected do throwError "lowering control {new}: {label}"
    | .ok _ => throwError "lowering control {new} was accepted"
  Lean.logInfo m!"QueueSafety tree: pinned <1>2 stays OMITTED, the variant is admitted, {treeControls.length} tree and {loweringControls.length} lowering controls passed"

private noncomputable def original : ProofSource := by_elab emitProof .original
private noncomputable def variant : ProofSource := by_elab emitProof .variant

open ProofFrontEnd.TemporalInvariant

/-- The intact tree's lowered statement and steps decompose; its leaves include `OMITTED`. -/
private noncomputable def originalDecomposition :
    Decomposition original.statement original.initialStep original.preserveStep where
  init := original.init
  invariant := original.invariant
  next := original.next
  observation := original.observation
  live := original.live
  primed := original.primed
  statement_eq := rfl
  initial_eq := rfl
  preserve_eq := rfl

private theorem original_leaves : original.leaves = [("1", .obvious), ("2", .omitted)] := rfl

/-- No certificate can be formed for the intact tree. -/
private theorem original_not_admitted :
    (original.leaves.all fun leaf => !leaf.2.unresolved) = false := rfl

private noncomputable def variantCertificate :
    Certificate variant.statement variant.initialStep variant.preserveStep where
  init := variant.init
  invariant := variant.invariant
  next := variant.next
  observation := variant.observation
  live := variant.live
  primed := variant.primed
  statement_eq := rfl
  initial_eq := rfl
  preserve_eq := rfl
  leaves := variant.leaves
  admitted := rfl

/-- The variant certifies the same lowered statement as the pinned tree, and
that is the statement characterized by `safety_denotation`. -/
private theorem variant_statement : variant.statement = original.statement := rfl
private theorem original_statement : original.statement = lowered.safety := rfl

/-- `TypeOK` holding forces a tuple queue: its first conjunct is sequence membership. -/
private theorem typeOK_tuple (profile : Profile) (env : Valuation V) (alphabet : SetData.{0})
    (capacity : Nat) (messages : env.rigid messagesId = Value.set alphabet)
    (bound : env.rigid capacityId = Value.integer capacity)
    (holds : profile.holds lowered.typeOK env) :
    QueueInvariant alphabet capacity (env.flexible queueId) := by
  classical
  have original := holds
  simp only [Profile.holds, lowered, CheckedExpr.eval, Term.eval, Term.evalList,
    Bool.false_eq_true, ite_false] at holds
  simp only [Sequences.external_apply profile.tagged profile.invalidSequence (arity := 1)
      seqSelected (by rfl),
    Sequences.external_apply profile.tagged profile.invalidSequence (arity := 1)
      lenSelected (by rfl),
    Sequences.external_apply profile.tagged profile.invalidSequence (arity := 2)
      leSelected (by rfl)] at holds
  rw [messages, bound] at holds
  simp only [Operations.base, DataElab.Tagged.Policy.collectionOperations, DataElab.Tagged.Policy.mem_value,
    Sequences.seq_apply, Value.seq_set, Value.mem_set] at holds
  by_cases member : alphabet.sequences.mem (env.flexible queueId)
  · obtain ⟨xs, tuple, _⟩ := SetData.mem_sequences_iff_tuple.mp member
    exact ⟨xs, tuple.symm,
      (typeOK_iff profile env alphabet capacity xs messages bound tuple.symm).mp original⟩
  · simp [Booleans.ofProp, member] at holds
    exact absurd holds profile.tagged.booleans.not_holds_false

private theorem prime_iff (profile : Profile) (ρ : RigidEnv V) (s t : QueueState) :
    variant.primed.toAction profile.interpretation ρ s t ↔ typeOK profile ρ t := Iff.rfl

private theorem initial_obligation (profile : Profile) (ρ : RigidEnv V) (alphabet : SetData.{0})
    (capacity : Nat) (messages : ρ messagesId = Value.set alphabet)
    (bound : ρ capacityId = Value.integer capacity) (s : QueueState)
    (init : variant.init.toStatePred profile.interpretation ρ s) :
    variant.invariant.toStatePred profile.interpretation ρ s :=
  invariant_typeOK profile ⟨ρ, s⟩ alphabet capacity messages bound
    (init_establishes profile ⟨ρ, s⟩ alphabet capacity init)

private theorem preserve_obligation (profile : Profile) (ρ : RigidEnv V) (alphabet : SetData.{0})
    (capacity : Nat) (messages : ρ messagesId = Value.set alphabet)
    (bound : ρ capacityId = Value.integer capacity) (s t : QueueState)
    (source : variant.invariant.toStatePred profile.interpretation ρ s)
    (step : (variant.next.toAction profile.interpretation ρ).bracket
      (variant.observation.eval profile.interpretation ρ) s t) :
    variant.primed.toAction profile.interpretation ρ s t := by
  apply invariant_typeOK profile ⟨ρ, t⟩ alphabet capacity messages bound
  apply next_preserves profile ⟨ρ, s, t⟩ alphabet capacity messages bound
    (typeOK_tuple profile ⟨ρ, s⟩ alphabet capacity messages bound source)
  rcases step with action | same
  · exact Or.inl action
  · have same : [t queueId] = [s queueId] := same
    exact Or.inr (List.cons.inj same).1

private theorem variant_obligations (profile : Profile) (ρ : RigidEnv V) (alphabet : SetData.{0})
    (capacity : Nat) (messages : ρ messagesId = Value.set alphabet)
    (bound : ρ capacityId = Value.integer capacity) :
    Obligations profile.interpretation ρ variantCertificate.init variantCertificate.invariant
      variantCertificate.next variantCertificate.primed variantCertificate.observation where
  initial := initial_obligation profile ρ alphabet capacity messages bound
  preserve := preserve_obligation profile ρ alphabet capacity messages bound
  prime _ _ primed := primed

/-- The proof-complete variant, certified by the generic invariant rule from
its two admitted leaves. The hypotheses are those of `queueSafety`. -/
private theorem certifiedQueueSafety (profile : Profile) (ρ : RigidEnv V) (alphabet : SetData.{0})
    (messages : ρ messagesId = Value.set alphabet) (σ : Behavior QueueState)
    (capacityAssumption : (lowered.capacity.toFormula profile.interpretation ρ).Sat σ) :
    (variant.statement.toFormula profile.interpretation ρ).Sat σ := by
  obtain ⟨capacity, bound⟩ := (capacity_iff profile ρ σ).mp capacityAssumption
  exact variantCertificate.sound profile.interpretation ρ
    (variant_obligations profile ρ alphabet capacity messages bound.symm) σ

/-- The intact tree reduces exactly to its `OMITTED` leaf: given the `<1>2`
obligation, the `OBVIOUS` leaf's evidence and the generic rule give the
statement. -/
private theorem original_of_preservation (profile : Profile) (ρ : RigidEnv V)
    (alphabet : SetData.{0}) (messages : ρ messagesId = Value.set alphabet) (σ : Behavior QueueState)
    (capacityAssumption : (lowered.capacity.toFormula profile.interpretation ρ).Sat σ)
    (omitted : ∀ s t, originalDecomposition.invariant.toStatePred profile.interpretation ρ s →
      (originalDecomposition.next.toAction profile.interpretation ρ).bracket
        (originalDecomposition.observation.eval profile.interpretation ρ) s t →
      originalDecomposition.primed.toAction profile.interpretation ρ s t) :
    (original.statement.toFormula profile.interpretation ρ).Sat σ := by
  obtain ⟨capacity, bound⟩ := (capacity_iff profile ρ σ).mp capacityAssumption
  exact originalDecomposition.sound profile.interpretation ρ
    ⟨initial_obligation profile ρ alphabet capacity messages bound.symm, omitted,
      fun _ _ primed => primed⟩ σ

open Lean in
run_cmd do
  let declarations := [``Decomposition.sound, ``Certificate.sound, ``original_leaves,
    ``original_not_admitted, ``variant_statement, ``original_statement, ``typeOK_tuple,
    ``prime_iff, ``initial_obligation, ``preserve_obligation, ``variant_obligations,
    ``certifiedQueueSafety, ``original_of_preservation]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ allowed) do
      throwError "unexpected axioms for {name}: {axioms}"
  -- Follow this file's declarations transitively: the certificate must not reach
  -- the manual statement proofs.
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut pending := [``certifiedQueueSafety]
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if seen.contains name then continue
    seen := seen.insert name
    if env.getModuleIdxFor? name |>.isNone then
      let some info := env.find? name | throwError "missing {name}"
      pending := info.getUsedConstantsAsSet.toList ++ pending
  for reused in [``next_preserves, ``init_establishes, ``typeOK_iff, ``Certificate.sound] do
    unless seen.contains reused do throwError "the walk did not reach {reused}"
  for manual in [``queueSafety, ``spec_entails_typeOK] do
    if seen.contains manual then throwError "certifiedQueueSafety reaches {manual}"
  logInfo m!"Axiom audit passed for {declarations.length} QueueSafety tree declarations; certifiedQueueSafety reaches neither queueSafety nor spec_entails_typeOK"

end Silmaril.Logic.Temporal.TLA.SourceAcceptance.BoundedQueue
