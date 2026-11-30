module

public import Silmaril.Logic.Temporal.TLA.DataElab.NamedFunctions.Source.Thms
import Silmaril.Logic.Temporal.TLA.Data.Tagged.Except.Thms
import all Silmaril.Logic.Temporal.TLA.Resolution.Names
public import Lean
public meta import Lean
meta import Silmaril.Logic.Temporal.TLA.DataElab.NamedFunctions.Source.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs

open Silmaril.Logic.Temporal.TLA Resolution DataElab Data.Tagged
open DataElab.NamedFunctions.Source

private meta abbrev root : ModuleId := "WriteThroughCache"
private meta abbrev actionSite : Site := ⟨root, [.unit 14]⟩
private meta abbrev queue : BindingId := .declared ⟨root, [.unit 0, .member 4]⟩
private meta abbrev cache : BindingId := .declared ⟨root, [.unit 0, .member 3]⟩
private meta abbrev memory : BindingId := .declared ⟨root, [.unit 0, .member 0]⟩
private meta abbrev vmemSite : Site := ⟨root, [.unit 12]⟩
private meta abbrev updateSite : Site := ⟨root, [.unit 14, .body, .body, .operand 2]⟩
private abbrev probeSite : Site := ⟨"PrimeProbe", [.unit 0, .body, .body]⟩
private abbrev DataTerm := DataElab.NamedFunctions.Source.Expr

meta section

open Lean

private def parse (name text : String) : Except String Surface.Module := do
  let m ← (Surface.Parser.parseModule text).mapError reprStr
  unless m.name == name do throw s!"expected module {name}, got {m.name}"
  return m

private def graph : IO Registry := do
  let some dir ← IO.getEnv "SILMARIL_TLA_VMEM_FIXTURES"
    | throw (IO.userError "the hash-checked WriteThroughCache directory is required")
  let standard := [("Naturals", Sequences.naturalsId), ("Sequences", Sequences.sequencesId)]
  let memory := ["MemoryInterface", "InternalMemory", "Memory"].map fun name => (name, name)
  let edges := [(root, root, standard ++ memory),
    ("Naturals", Sequences.naturalsId, []), ("Sequences", Sequences.sequencesId, standard.take 1),
    ("MemoryInterface", "MemoryInterface", []),
    ("InternalMemory", "InternalMemory", memory.take 1), ("Memory", "Memory", memory.take 2)]
  edges.mapM fun (name, id, imports) => do
    let src ← IO.FS.readFile (System.FilePath.mk dir / (name ++ ".tla"))
    return (id, .parsed (← IO.ofExcept (parse name src)) imports)

private def resolveGraph (inputs : Registry) (name : ModuleId) : Except String CheckedRegistry :=
  (resolveWith .namedFunctionInstanceSyntax inputs name).mapError reprStr

private def requireRef (registry : CheckedRegistry) (site : Site) (id : BindingId) : Except String Unit :=
  unless ((registry.moduleAt site.moduleId).bind (·.referenceAt site.path)).map (·.target) == some id do
    throw s!"unexpected binding at {reprStr site}: expected {reprStr id}"

private def checkOriginal (registry : CheckedRegistry) : Except String DataTerm := do
  let some m := registry.moduleAt root | throw "missing WriteThroughCache"
  unless (m.bindingAt (.ident "MemQRd")).map (·.id) == some (.declared actionSite) &&
      (m.bindingAt (.ident "vmem")).map (·.id) == some (.declared vmemSite) &&
      (m.assumptionAt 2).isSome do
    throw "expected the original MemQRd, vmem and QLen assumption"
  let levels ← (Levels.check registry).mapError reprStr
  let site := actionSite.child .body
  unless levels.expressionAt site == some (.fixed .action) &&
      levels.expressionAt updateSite == some (.fixed .action) do
    throw "expected the original action and cache assignment sites"
  for i in [0, 1] do
    let rhs := (site.child (.letDecl i)).child .body
    let head := rhs.child (.operand 0)
    requireRef registry head (.declared ⟨Sequences.sequencesId, [.unit 5]⟩)
    requireRef registry (head.child (.argument 0)) queue
  let rhs := updateSite.child (.operand 1)
  let tail := ((site.child .body).child (.operand 1)).child (.operand 1)
  requireRef registry tail (.declared ⟨Sequences.sequencesId, [.unit 6]⟩)
  requireRef registry (tail.child (.argument 0)) queue
  let clause := rhs.child (.update 0)
  requireRef registry (rhs.child (.operand 0)) cache
  requireRef registry ((clause.child (.updateComponent 0)).child (.argument 0))
    (.declared (site.child (.letDecl 0)))
  requireRef registry (((clause.child (.updateComponent 1)).child (.argument 0)).child (.operand 0))
    (.declared (site.child (.letDecl 1)))
  requireRef registry ((clause.child .body).child (.operand 0)) (.declared vmemSite)
  requireRef registry (((clause.child .body).child (.operand 1)).child (.operand 0))
    (.declared (site.child (.letDecl 1)))
  let action ← (lowerActionData registry 96 (.declared actionSite)).mapError reprStr
  let .junction .conjunction [_, .eq false _ (.cases [(_, .function _ origin _ _ _ _)] none), _, _] :=
    action.term | throw s!"expected the original Tail CASE in MemQRd: {reprStr action.term}"
  unless origin == ⟨Sequences.sequencesId, [.unit 6, .body, .arm 0, .operand 1]⟩ do
    throw "expected the original Sequences.Tail function constructor"
  return action.term

private def primeProbe (inputs : Registry) : Except String DataTerm := do
  let source ← parse "PrimeProbe" r"---- MODULE PrimeProbe ----
EXTENDS WriteThroughCache
Probe == LET p == Head(memQ)[1]
             r == Head(memQ)[2]
             f == FALSE
             i == FALSE
         IN cache' = [cache EXCEPT ![p][r.adr] = vmem'[r.adr]]
====
"
  let registry ← resolveGraph (("PrimeProbe", .parsed source [(root, root)]) :: inputs) "PrimeProbe"
  return (← (lowerActionData registry 96 (.declared ⟨"PrimeProbe", [.unit 0]⟩)).mapError reprStr).term

deriving instance ToExpr for Resolution.Fixity
deriving instance ToExpr for Resolution.Name
deriving instance ToExpr for Step
deriving instance ToExpr for Site
deriving instance ToExpr for BindingId
deriving instance ToExpr for Logic
deriving instance ToExpr for Surface.Junction

-- Quote actual lowering output so the endpoint equations depend on kernel-checked term shapes.
private partial def quote (term : DataTerm) : Elab.Term.TermElabM Lean.Expr := do
  let node := fun ctor fields => mkAppN (mkConst ctor)
    (#[mkConst ``Sequences.signature, mkConst ``Fragment.collections] ++ fields)
  let type := mkConst ``DataElab.NamedFunctions.Source.Expr
  let proof ← Meta.mkEqRefl (mkConst ``Fragment.collections)
  let quoteList := fun items => do Meta.mkListLit type (← items.mapM quote)
  match term with
  | .flexible id => return node ``Term.flexible #[toExpr id]
  | .witness slot => return node ``Term.witness #[toExpr slot]
  | .numeral n => return node ``Term.numeral #[toExpr n]
  | .string _ s => return node ``Term.string #[proof, toExpr s]
  | .prime site e => return node ``Term.prime #[toExpr site, ← quote e]
  | .eq neg l r => return node ``Term.eq #[toExpr neg, ← quote l, ← quote r]
  | .mem neg l r => return node ``Term.mem #[toExpr neg, ← quote l, ← quote r]
  | .logic op l r => return node ``Term.logic #[toExpr op, ← quote l, ← quote r]
  | .junction kind args => return node ``Term.junction #[toExpr kind, ← quoteList args]
  | .tuple _ args => return node ``Term.tuple #[proof, ← quoteList args]
  | .ite c t f => return node ``Term.ite #[← quote c, ← quote t, ← quote f]
  | .index _ fn key => return node ``Term.index #[proof, ← quote fn, ← quote key]
  | .graphDomain _ arg => return node ``Term.graphDomain #[proof, ← quote arg]
  | .choose slot bound body =>
    let bound ← match bound with
      | none => pure (mkApp (mkConst ``Option.none [0]) type)
      | some range => Meta.mkAppM ``Option.some #[← quote range]
    return node ``Term.choose #[toExpr slot, bound, ← quote body]
  | .cases [(guard, result)] none =>
    let arm ← Meta.mkAppM ``Prod.mk #[← quote guard, ← quote result]
    let arms ← Meta.mkListLit (← Meta.inferType arm) [arm]
    return node ``Term.cases #[arms, mkApp (mkConst ``Option.none [0]) type]
  | .function _ site id slot bound body =>
    return node ``Term.function #[proof, toExpr site, toExpr id, toExpr slot, ← quote bound, ← quote body]
  | .except _ base [(slot, keys, body)] =>
    let keys ← quoteList keys
    let entry ← Meta.mkAppM ``Prod.mk #[toExpr slot, ← Meta.mkAppM ``Prod.mk #[keys, ← quote body]]
    let clauses ← Meta.mkListLit (← Meta.inferType entry) [entry]
    return node ``Term.except #[proof, ← quote base, clauses]
  | .external id arity _ args =>
    let admitted ← Meta.mkEqRefl (toExpr (some arity))
    return node ``Term.external #[toExpr id, toExpr arity, admitted, ← quoteList args]
  | _ => throwError "unexpected MemQRd term: {reprStr term}"

end

private def originalAction : Expr := by_elab
  let inputs ← graph
  let registry ← Lean.ofExcept (resolveGraph inputs root)
  unless registry.modules.length == 6 &&
      registry.modules.all (fun (_, m) => m.source.isSome && m.selectedUnit.isNone) do
    throwError "expected all six intact parsed modules"
  quote (← Lean.ofExcept (checkOriginal registry))

private def primedUpdate : Expr := by_elab
  quote (← Lean.ofExcept (primeProbe (← graph)))

private noncomputable def predecessor (old : Nat) : Predecessor :=
  ⟨vmemSite.child .body |>.child (.letDecl 0), old + 1, old + 2, old + 3, queue, memory,
    by omega, by omega⟩

private noncomputable def headTerm : Expr := .index rfl (.flexible queue) (.numeral 1)
private noncomputable def processTerm : Expr := .index rfl headTerm (.numeral 1)
private noncomputable def addressTerm : Expr := .index rfl (.index rfl headTerm (.numeral 2)) (.string rfl "adr")

private noncomputable def updateTerm (site : Site) (old : Nat) (value : Expr) : Expr :=
  .eq false (.prime (site.child (.operand 0)) (.flexible cache))
    (.except rfl (.flexible cache) [(old, [processTerm, addressTerm], .index rfl value addressTerm)])

private noncomputable def frame : List BindingId :=
  [.declared ⟨"MemoryInterface", [.unit 0, .member 0]⟩, memory,
    .declared ⟨root, [.unit 0, .member 2]⟩, .declared ⟨root, [.unit 0, .member 1]⟩]

private def tailExpression : Expr :=
  match originalAction with
  | .junction .conjunction [_, .eq false _ tail, _, _] => tail
  | _ => .boolean false

private noncomputable def readGuards : Expr :=
  .logic .and (.eq true (.flexible queue) (.tuple rfl []))
    (.eq false (.index rfl (.index rfl headTerm (.numeral 2)) (.string rfl "op")) (.string rfl "Rd"))

private noncomputable def frameTerm : Expr := .tuple rfl (frame.map .flexible)

set_option maxRecDepth 1200 in
private theorem original_action_shape :
    originalAction = .junction .conjunction [readGuards,
      .eq false (.prime ⟨root, [.unit 14, .body, .body, .operand 1, .operand 0]⟩ (.flexible queue))
        tailExpression,
      updateTerm updateSite 2 (predecessor 2).term,
      .eq false (.prime ⟨root, [.unit 14, .body, .body, .operand 3]⟩ frameTerm) frameTerm] := rfl

set_option maxRecDepth 1200 in
private theorem primed_update_shape :
    primedUpdate = updateTerm probeSite 0
      (.prime ⟨"PrimeProbe", [.unit 0, .body, .body, .operand 1, .update 0, .body, .operand 0]⟩
        (predecessor 0).term) := rfl

private noncomputable def evalAction (term : Expr) (policy : Tagged.Policy)
    (invalid : Tagged.CollectionPolicy) (sequence : SequencePolicy) (graph : Unspecified)
    (e : Endpoints.EndpointValuation Value) : Value :=
  term.eval (policy.collectionOperations invalid graph) policy.booleans
    (Sequences.external policy sequence) ⟨e.rigid, e.source⟩ (fun _ => .set .empty) e.target

private noncomputable def updatedCache (graph : Unspecified) (source : BindingId → Value)
    (view : Value) : Value :=
  let entry := (source queue).apply graph (.integer 1)
  let p := entry.apply graph (.integer 1)
  let a := (entry.apply graph (.integer 2)).apply graph (.string "adr")
  (source cache).updatePath graph [p, a] (fun _ => view.apply graph a)

private theorem cache_update_value (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (sequence : SequencePolicy) (graph : Unspecified) (e : Endpoints.EndpointValuation Value)
    (site : Site) (old : Nat) (term : Expr) (view : Value)
    (h : ∀ witnesses, term.eval (policy.collectionOperations invalid graph) policy.booleans
      (Sequences.external policy sequence) ⟨e.rigid, e.source⟩ witnesses e.target = view) :
    evalAction (updateTerm site old term) policy invalid sequence graph e =
      policy.booleans.ofProp (e.target cache = updatedCache graph e.source view) := by
  simp only [Tagged.Policy.collectionOperations, Tagged.Policy.operations] at h
  simp only [updateTerm, evalAction, updatedCache, Term.eval, Term.evalClauses,
    Bool.false_eq_true, ite_false, Operations.collection, cast_eq, Tagged.Policy.collectionOperations,
    Tagged.Policy.operations, List.map_cons, List.map_nil, Term.evalList,
    Value.updateClauses_cons, Value.updateClauses_nil, headTerm, processTerm, addressTerm, h]
  rfl

private theorem primed_update_endpoints (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (sequence : SequencePolicy) (graph : Unspecified) (e : Endpoints.EndpointValuation Value)
    (entries : List Value) (h : e.target queue = .tuple entries) :
    policy.booleans.holds (evalAction primedUpdate policy invalid sequence graph e) ↔
      e.target cache = updatedCache graph e.source
        (NamedFunctions.vmem graph (e.target memory) entries) := by
  rw [primed_update_shape, cache_update_value policy invalid sequence graph e _ _ _ _
      (fun w => (predecessor 0).eval_prime_eq_vmem _ policy invalid sequence graph e w entries h),
    Booleans.holds_ofProp]
  rfl

private noncomputable def readTag (graph : Unspecified) (source : BindingId → Value) : Value :=
  (((source queue).apply graph (.integer 1)).apply graph (.integer 2)).apply graph (.string "op")

private theorem read_guards_value (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (sequence : SequencePolicy) (graph : Unspecified) (e : Endpoints.EndpointValuation Value) :
    evalAction readGuards policy invalid sequence graph e = policy.booleans.ofProp
      (e.source queue ≠ .tuple [] ∧ readTag graph e.source = .string "Rd") := by
  classical
  let B := policy.booleans
  let p := e.source queue ≠ .tuple []
  let q := readTag graph e.source = .string "Rd"
  change Logic.and.eval B (B.ofProp p) (B.ofProp q) = B.ofProp (p ∧ q)
  have distinct : B.trueValue ≠ B.falseValue := fun h => B.not_holds_false (h ▸ B.holds_true)
  by_cases hp : p <;> by_cases hq : q <;>
    simp [Logic.eval, Logic.holds, Booleans.IsBoolean, Booleans.ofProp, hp, hq, distinct, B.holds_true]

open Classical in
private theorem holds_conjunction (B : Booleans Value) (ps : List Prop) :
    let values := ps.map B.ofProp
    B.holds (if B.falseValue ∈ values then B.falseValue
      else if ∀ v ∈ values, B.IsBoolean v then B.trueValue
      else B.invalid (.junction .conjunction) values) ↔ ∀ p ∈ ps, p := by
  dsimp only
  have boolean (v : Value) (hv : v ∈ ps.map B.ofProp) : B.IsBoolean v := by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hv
    by_cases h : p <;> simp [Booleans.IsBoolean, h]
  have noFalse : (∀ p ∈ ps, p) ↔ B.falseValue ∉ ps.map B.ofProp := by
    constructor
    · intro all h
      obtain ⟨p, hp, eq⟩ := List.mem_map.mp h
      exact B.not_holds_false (eq ▸ (B.holds_ofProp p).mpr (all p hp))
    · intro h p hp
      by_contra notP
      exact h (List.mem_map.mpr ⟨p, hp, by simp [notP]⟩)
  rw [noFalse, ite_eq_left boolean]
  by_cases h : B.falseValue ∈ ps.map B.ofProp <;> simp [h, B.holds_true, B.not_holds_false]

/-- The original read action, with its queue assignment evaluated by the
expanded pinned Tail body. The tuple premise is needed for the vmem equation. -/
private theorem original_action_endpoints (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (sequence : SequencePolicy) (graph : Unspecified) (e : Endpoints.EndpointValuation Value)
    (entries : List Value) (h : e.source queue = .tuple entries) :
    policy.booleans.holds (evalAction originalAction policy invalid sequence graph e) ↔
      (e.source queue ≠ .tuple [] ∧ readTag graph e.source = .string "Rd") ∧
      e.target queue = evalAction tailExpression policy invalid sequence graph e ∧
      e.target cache = updatedCache graph e.source (NamedFunctions.vmem graph (e.source memory) entries) ∧
      Value.tuple (frame.map e.target) = Value.tuple (frame.map e.source) := by
  classical
  rw [original_action_shape]
  let B := policy.booleans
  let guards := e.source queue ≠ .tuple [] ∧ readTag graph e.source = .string "Rd"
  let pop := e.target queue = evalAction tailExpression policy invalid sequence graph e
  let update := e.target cache = updatedCache graph e.source
    (NamedFunctions.vmem graph (e.source memory) entries)
  let unchanged := Value.tuple (frame.map e.target) = Value.tuple (frame.map e.source)
  let values := [evalAction readGuards policy invalid sequence graph e, B.ofProp pop,
    evalAction (updateTerm updateSite 2 (predecessor 2).term) policy invalid sequence graph e,
    B.ofProp unchanged]
  change B.holds (if B.falseValue ∈ values then B.falseValue
    else if ∀ v ∈ values, B.IsBoolean v then B.trueValue
    else B.invalid (.junction .conjunction) values) ↔ guards ∧ pop ∧ update ∧ unchanged
  have update_value := cache_update_value policy invalid sequence graph e updateSite 2 _ _
    (fun w => (predecessor 2).eval_eq_vmem policy invalid sequence graph e w entries h)
  have values_eq : values = [guards, pop, update, unchanged].map B.ofProp := by
    simp only [values, read_guards_value, update_value, List.map_cons, List.map_nil]
    rfl
  rw [values_eq]
  refine (holds_conjunction B [guards, pop, update, unchanged]).trans ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro holds
    exact ⟨holds _ (Or.inl rfl), holds _ (Or.inr (Or.inl rfl)),
      holds _ (Or.inr (Or.inr (Or.inl rfl))), holds _ (Or.inr (Or.inr (Or.inr rfl)))⟩
  · rintro ⟨guardsHold, popHolds, updateHolds, frameHolds⟩ p (rfl | rfl | rfl | rfl) <;> assumption

open Lean in
run_cmd do
  let names := [``original_action_shape, ``original_action_endpoints, ``primed_update_shape,
    ``primed_update_endpoints, ``Predecessor.eval_eq_vmem, ``Predecessor.eval_prime_eq_vmem,
    ``lowerActionData, ``CheckedAction.eval]
  for name in names do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  logInfo "MemQRd endpoint and prime scope equations passed the axiom audit"
