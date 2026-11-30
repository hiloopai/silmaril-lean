module

public import Silmaril.Logic.Temporal.TLA.DataElab.WriteThroughCache.Thms
import all Silmaril.Logic.Temporal.TLA.DataElab.WriteThroughCache.Defs
meta import Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Predecessor.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs
public import Lean
public meta import Lean
public import Silmaril.Logic.Temporal.TLA.Resolution.Names
public import Silmaril.Logic.Temporal.TLA.Surface.Defs
public import Silmaril.Logic.Temporal.TLA.DataElab.Semantics
import all Silmaril.Logic.Temporal.TLA.Resolution.Names

open Silmaril.Logic.Temporal.TLA Resolution DataElab WriteThroughCache

meta section

open Lean

private def replay : IO (SourceTerm × SourceTerm) := do
  let some dir ← IO.getEnv "SILMARIL_TLA_MEMORY_FIXTURES"
    | throw (IO.userError "the pinned WriteThroughCache fixture directory is required")
  let standards := [("Naturals", Sequences.naturalsId), ("Sequences", Sequences.sequencesId)]
  let memory := ["MemoryInterface", "InternalMemory", "Memory"].map fun name => (name, name)
  let edges : List (String × ModuleId × ImportMap) := [
    (moduleId, moduleId, standards ++ memory),
    ("Naturals", Sequences.naturalsId, []), ("Sequences", Sequences.sequencesId, standards.take 1),
    ("MemoryInterface", "MemoryInterface", []),
    ("InternalMemory", "InternalMemory", memory.take 1), ("Memory", "Memory", memory.take 2)]
  let inputs ← edges.mapM fun (name, id, imports) => do
    let raw ← IO.FS.readFile (System.FilePath.mk dir / (name ++ ".tla"))
    let source ← IO.ofExcept ((Surface.Parser.parseModule raw).mapError reprStr)
    unless source.name == name do throw (IO.userError s!"unexpected parsed module {source.name}")
    pure (id, ModuleInput.parsed source imports)
  let registry ← IO.ofExcept ((resolveWith .namedFunctionInstanceSyntax inputs moduleId).mapError reprStr)
  unless registry.modules.length == 6 &&
      registry.modules.all (fun (_, m) => m.source.isSome && m.selectedUnit.isNone) do
    throw (IO.userError "expected all six intact parsed modules")
  let some root := registry.moduleAt moduleId | throw (IO.userError "missing WriteThroughCache")
  for (name, unit) in [("RdMiss", 9), ("DoWr", 11), ("Next", 16)] do
    unless (root.bindingAt (.ident name)).map (·.id) == some (.declared ⟨moduleId, [.unit unit]⟩) do
      throw (IO.userError s!"unexpected declaration for {name}")
  unless (root.assumptionAt 2).isSome do throw (IO.userError "missing the original QLen assumption")
  let checked ← IO.ofExcept ((Temporal.lowerActionWithPredecessor registry [] interfaceSignature 96
    (.declared ⟨moduleId, [.unit 16]⟩)).mapError reprStr)
  let .junction .disjunction [.data ⟨.bounded _ (.quant .exists)
      [([.name 0], .rigid domain)]
      (.junction .disjunction [_, .logic .or (.logic .or rdMiss _) doWr, _]), [], _⟩, _] :=
      checked.predicate | throw (IO.userError "unexpected Next processor scope")
  unless domain == proc do throw (IO.userError "unexpected Proc binding")
  return (rdMiss, doWr)

deriving instance ToExpr for Resolution.Fixity
deriving instance ToExpr for Resolution.Name
deriving instance ToExpr for Step
deriving instance ToExpr for Site
deriving instance ToExpr for BindingId
deriving instance ToExpr for Logic
deriving instance ToExpr for Surface.Junction

-- Reify the terms returned by production lowering for the kernel equality below.
private partial def quoteTerm (term : SourceTerm) : Elab.Term.TermElabM Expr := do
  let sig := mkConst ``Signature
  let fragment := mkConst ``Fragment.collections
  let node := fun ctor args => mkAppN (mkConst ctor) (#[sig, fragment] ++ args)
  let type := node ``DataElab.Term #[]
  let list := fun items => do Meta.mkListLit type (← items.mapM quoteTerm)
  let proof ← Meta.mkEqRefl fragment
  match term with
  | .flexible id => return node ``Term.flexible #[toExpr id]
  | .rigid id => return node ``Term.rigid #[toExpr id]
  | .witness slot => return node ``Term.witness #[toExpr slot]
  | .numeral n => return node ``Term.numeral #[toExpr n]
  | .string _ value => return node ``Term.string #[proof, toExpr value]
  | .prime site t => return node ``Term.prime #[toExpr site, ← quoteTerm t]
  | .eq neg l r => return node ``Term.eq #[toExpr neg, ← quoteTerm l, ← quoteTerm r]
  | .mem neg l r => return node ``Term.mem #[toExpr neg, ← quoteTerm l, ← quoteTerm r]
  | .logic op l r => return node ``Term.logic #[toExpr op, ← quoteTerm l, ← quoteTerm r]
  | .junction kind items => return node ``Term.junction #[toExpr kind, ← list items]
  | .ite condition yes no => return node ``Term.ite #[← quoteTerm condition, ← quoteTerm yes, ← quoteTerm no]
  | .function _ site id slot bound body =>
    return node ``Term.function #[proof, toExpr site, toExpr id, toExpr slot, ← quoteTerm bound, ← quoteTerm body]
  | .index _ fn key => return node ``Term.index #[proof, ← quoteTerm fn, ← quoteTerm key]
  | .tuple _ items => return node ``Term.tuple #[proof, ← list items]
  | .except _ root clauses =>
    let keysType ← Meta.mkAppM ``List #[type]
    let restType ← Meta.mkAppM ``Prod #[keysType, type]
    let clauseType ← Meta.mkAppM ``Prod #[mkConst ``Nat, restType]
    let entries ← clauses.mapM fun (slot, keys, body) => do
      let rest ← Meta.mkAppM ``Prod.mk #[← list keys, ← quoteTerm body]
      Meta.mkAppM ``Prod.mk #[toExpr slot, rest]
    return node ``Term.except #[proof, ← quoteTerm root, ← Meta.mkListLit clauseType entries]
  | .external id arity _ args =>
    let key := toExpr id
    let expected ← Meta.mkEq (mkApp sig key) (toExpr (some arity))
    let admitted ← Elab.Term.elabTerm (← `(by
      simp [Signature, Sequences.parsedSignature, Sequences.parsedOperatorAt, Sequences.parsedLenId,
        Sequences.parsedNumericAt, Sequences.naturalsId, Sequences.sequencesId, Sequences.revision,
        List.lookup, Sequences.Operator.arity, Tagged.NumericPrimitive.arity, Data.Tagged.SequenceOp.arity]))
      (some expected)
    return node ``Term.external #[key, toExpr arity, admitted, ← list args]
  | .choose slot bound body =>
    let bound ← match bound with
      | none => pure (mkApp (mkConst ``Option.none [0]) type)
      | some range => Meta.mkAppM ``Option.some #[← quoteTerm range]
    return node ``Term.choose #[toExpr slot, bound, ← quoteTerm body]
  | .graphDomain _ operand => return node ``Term.graphDomain #[proof, ← quoteTerm operand]
  | _ => throwError "unexpected replayed enqueue term: {reprStr term}"

end

private def sourceBranches : SourceTerm × SourceTerm := by_elab
  let (rdMiss, doWr) ← replay
  Lean.Meta.mkAppM ``Prod.mk #[← quoteTerm rdMiss, ← quoteTerm doWr]

set_option maxRecDepth 2048 in
private theorem exact_replay : sourceBranches = (rdMissTerm, doWrTerm) := rfl

open Lean in
run_cmd do
  let declarations := [``exact_replay, ``length_agrees, ``append_agrees, ``rdMiss_denotation, ``doWr_denotation]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  logInfo m!"Axiom audit passed for {declarations.length} WriteThroughCache enqueue declarations"
