module

public import Silmaril.Logic.Temporal.TLA.DataElab.NamedFunctions.Source.Thms
import Silmaril.Logic.Temporal.TLA.Data.Tagged.Except.Thms
import all Silmaril.Logic.Temporal.TLA.Resolution.Names
public import Lean
public meta import Lean
meta import all Silmaril.Logic.Temporal.TLA.DataElab.Defs
meta import all Silmaril.Logic.Temporal.TLA.DataElab.NamedFunctions.Source.Defs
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

private def cacheUpdate (registry : CheckedRegistry) : Except String DataTerm := do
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
  let (_, .letIn declarations (.junction .conjunction conjuncts)) ←
    (definitionBody registry (.declared actionSite)).mapError reprStr
    | throw "expected the original MemQRd LET and conjuncts"
  let some update := conjuncts[2]? | throw "missing original cache assignment"
  for i in [0, 1] do
    let rhs := (site.child (.letDecl i)).child .body
    let head := rhs.child (.operand 0)
    requireRef registry head (.declared ⟨Sequences.sequencesId, [.unit 5]⟩)
    requireRef registry (head.child (.argument 0)) queue
  let rhs := updateSite.child (.operand 1)
  let clause := rhs.child (.update 0)
  requireRef registry (rhs.child (.operand 0)) cache
  requireRef registry ((clause.child (.updateComponent 0)).child (.argument 0))
    (.declared (site.child (.letDecl 0)))
  requireRef registry (((clause.child (.updateComponent 1)).child (.argument 0)).child (.operand 0))
    (.declared (site.child (.letDecl 1)))
  requireRef registry ((clause.child .body).child (.operand 0)) (.declared vmemSite)
  requireRef registry (((clause.child .body).child (.operand 1)).child (.operand 0))
    (.declared (site.child (.letDecl 1)))
  let action := do
    let locals ← lowerLetContext (signature := Sequences.signature) (fragment := .collections)
      [] site declarations
    lowerActionExpression registry 96 locals updateSite (.expression update)
  let (term, _) ← (action.run 0).mapError reprStr
  unless term.isWellFormed [] do throw "MemQRd cache assignment failed witness scope"
  return term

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

-- Quote actual lowering output so the endpoint equations depend on kernel-checked term shapes.
private partial def quote (term : DataTerm) : Elab.Term.TermElabM Lean.Expr := do
  let node := fun ctor fields => mkAppN (mkConst ctor)
    (#[mkConst ``Sequences.signature, mkConst ``Fragment.collections] ++ fields)
  let type := mkConst ``DataElab.NamedFunctions.Source.Expr
  let proof ← Meta.mkEqRefl (mkConst ``Fragment.collections)
  match term with
  | .flexible id => return node ``Term.flexible #[toExpr id]
  | .witness slot => return node ``Term.witness #[toExpr slot]
  | .numeral n => return node ``Term.numeral #[toExpr n]
  | .string _ s => return node ``Term.string #[proof, toExpr s]
  | .prime site e => return node ``Term.prime #[toExpr site, ← quote e]
  | .eq neg l r => return node ``Term.eq #[toExpr neg, ← quote l, ← quote r]
  | .ite c t f => return node ``Term.ite #[← quote c, ← quote t, ← quote f]
  | .index _ fn key => return node ``Term.index #[proof, ← quote fn, ← quote key]
  | .choose slot none body =>
    return node ``Term.choose #[toExpr slot, mkApp (mkConst ``Option.none [0]) type, ← quote body]
  | .function _ site id slot bound body =>
    return node ``Term.function #[proof, toExpr site, toExpr id, toExpr slot, ← quote bound, ← quote body]
  | .except _ base [(slot, keys, body)] =>
    let keys ← Meta.mkListLit type (← keys.mapM quote)
    let entry ← Meta.mkAppM ``Prod.mk #[toExpr slot, ← Meta.mkAppM ``Prod.mk #[keys, ← quote body]]
    let clauses ← Meta.mkListLit (← Meta.inferType entry) [entry]
    return node ``Term.except #[proof, ← quote base, clauses]
  | .external id arity _ args =>
    let admitted ← Meta.mkEqRefl (toExpr (some arity))
    return node ``Term.external #[toExpr id, toExpr arity, admitted, ← Meta.mkListLit type (← args.mapM quote)]
  | _ => throwError "unexpected MemQRd term: {reprStr term}"

end

private def originalUpdate : Expr := by_elab
  let inputs ← graph
  let registry ← Lean.ofExcept (resolveGraph inputs root)
  unless registry.modules.length == 6 &&
      registry.modules.all (fun (_, m) => m.source.isSome && m.selectedUnit.isNone) do
    throwError "expected all six intact parsed modules"
  quote (← Lean.ofExcept (cacheUpdate registry))

private def primedUpdate : Expr := by_elab
  quote (← Lean.ofExcept (primeProbe (← graph)))

private noncomputable def predecessor : Predecessor :=
  ⟨vmemSite.child .body |>.child (.letDecl 0), 1, 2, 3, queue, memory, by decide, by decide⟩

private noncomputable def headTerm : Expr := .index rfl (.flexible queue) (.numeral 1)
private noncomputable def processTerm : Expr := .index rfl headTerm (.numeral 1)
private noncomputable def addressTerm : Expr := .index rfl (.index rfl headTerm (.numeral 2)) (.string rfl "adr")

private noncomputable def updateTerm (site : Site) (value : Expr) : Expr :=
  .eq false (.prime (site.child (.operand 0)) (.flexible cache))
    (.except rfl (.flexible cache) [(0, [processTerm, addressTerm], .index rfl value addressTerm)])

set_option maxRecDepth 1200 in
private theorem original_update_shape :
    originalUpdate = updateTerm updateSite predecessor.term := rfl

set_option maxRecDepth 1200 in
private theorem primed_update_shape :
    primedUpdate = updateTerm probeSite
      (.prime ⟨"PrimeProbe", [.unit 0, .body, .body, .operand 1, .update 0, .body, .operand 0]⟩
        predecessor.term) := rfl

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

private theorem cache_update_denotation (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (sequence : SequencePolicy) (graph : Unspecified) (e : Endpoints.EndpointValuation Value)
    (site : Site) (term : Expr) (view : Value)
    (h : ∀ witnesses, term.eval (policy.collectionOperations invalid graph) policy.booleans
      (Sequences.external policy sequence) ⟨e.rigid, e.source⟩ witnesses e.target = view) :
    policy.booleans.holds (evalAction (updateTerm site term) policy invalid sequence graph e) ↔
      e.target cache = updatedCache graph e.source view := by
  simp only [Tagged.Policy.collectionOperations, Tagged.Policy.operations] at h
  simp only [updateTerm, evalAction, updatedCache, Term.eval, Term.evalClauses, Booleans.holds_ofProp,
    Bool.false_eq_true, ite_false, Operations.collection, cast_eq, Tagged.Policy.collectionOperations,
    Tagged.Policy.operations, List.map_cons, List.map_nil, Term.evalList,
    Value.updateClauses_cons, Value.updateClauses_nil, headTerm, processTerm, addressTerm, h]
  rfl

private theorem original_update_endpoints (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (sequence : SequencePolicy) (graph : Unspecified) (e : Endpoints.EndpointValuation Value)
    (entries : List Value) (h : e.source queue = .tuple entries) :
    policy.booleans.holds (evalAction originalUpdate policy invalid sequence graph e) ↔
      e.target cache = updatedCache graph e.source
        (NamedFunctions.vmem graph (e.source memory) entries) := by
  rw [original_update_shape]
  exact cache_update_denotation policy invalid sequence graph e _ _ _
    (fun w => predecessor.eval_eq_vmem policy invalid sequence graph e w entries h)

private theorem primed_update_endpoints (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (sequence : SequencePolicy) (graph : Unspecified) (e : Endpoints.EndpointValuation Value)
    (entries : List Value) (h : e.target queue = .tuple entries) :
    policy.booleans.holds (evalAction primedUpdate policy invalid sequence graph e) ↔
      e.target cache = updatedCache graph e.source
        (NamedFunctions.vmem graph (e.target memory) entries) := by
  rw [primed_update_shape]
  exact cache_update_denotation policy invalid sequence graph e _ _ _
    (fun w => predecessor.eval_prime_eq_vmem _ policy invalid sequence graph e w entries h)

open Lean in
run_cmd do
  let names := [``original_update_shape, ``primed_update_shape, ``original_update_endpoints,
    ``primed_update_endpoints, ``Predecessor.eval_eq_vmem, ``Predecessor.eval_prime_eq_vmem]
  for name in names do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  logInfo "MemQRd cache assignment and prime scope equations passed the axiom audit"
