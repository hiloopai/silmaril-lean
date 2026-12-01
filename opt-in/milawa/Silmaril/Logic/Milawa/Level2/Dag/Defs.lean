module

public import Silmaril.Logic.Milawa.Level2.Recipe.Defs
public import Silmaril.Logic.Milawa.Level2.Dag.Facts
public import Std.Data.HashMap.Basic

@[expose] public section

namespace Silmaril.Milawa.Level2

mutual
  /-- Check a recipe against the conclusions of previously proved input appeals. -/
  def Recipe.checkConclusion (ctx : Context) (arity : String → Nat → Bool)
      (bindings : Bindings) (inputs : List Formula) :
      Recipe → Option Formula
    | .input index => inputs[index]?
    | .step rule result premises => do
      let formula ← result.instantiate bindings
      let conclusions ← checkConclusions ctx arity bindings inputs premises
      if checkStepWithArity ctx arity rule.method formula conclusions none then some formula else none

  def Recipe.checkConclusions (ctx : Context) (arity : String → Nat → Bool)
      (bindings : Bindings) (inputs : List Formula) :
      List Recipe → Option (List Formula)
    | [] => some []
    | p :: ps =>
      return (← p.checkConclusion ctx arity bindings inputs) :: (← checkConclusions ctx arity bindings inputs ps)
end

/-- An appeal whose operands name earlier nodes in the same proof file. -/
structure DagNode where
  method : Method
  conclusion : Formula
  premises : List Nat
  extras : Option Substitution

def DagNode.check (ctx : Context) (arity : String → Nat → Bool) (node : DagNode) (premises : List Formula) : Bool :=
  match ruleFor node.method with
  | none => checkStepWithArity ctx arity node.method node.conclusion premises node.extras
  | some rule =>
    match rule.matchStepWithArity arity node.conclusion premises node.extras with
    | none => false
    | some bindings => rule.recipe.checkConclusion ctx arity bindings premises == some node.conclusion

/-- Apply a checked symbolic recipe to resolved premises. The soundness
proof obtains their arities from the validated graph prefix. -/
def DagNode.checkComposed (ctx : Context) (arity : String → Nat → Bool)
    (node : DagNode) (premises : List Formula) : Bool :=
  match certifiedRuleFor node.method with
  | some recipe => (recipe.val.matchStepWithArity arity node.conclusion premises node.extras).isSome
  | none => node.check ctx arity premises

/-- The index scope is one graph, checked in a single fixed context per invocation. -/
structure Dag where
  nodes : Array DagNode
  roots : List Nat

def Dag.claims (dag : Dag) : Option (List Formula) :=
  dag.roots.mapM fun index => (dag.nodes[index]?).map DagNode.conclusion

def Dag.checkNode (ctx : Context) (arity : String → Nat → Bool)
    (prior : Array Formula) (node : DagNode) :
    Option (Array Formula) := do
  let premises ← node.premises.mapM (fun i => prior[i]?)
  if node.checkComposed ctx arity premises then some (prior.push node.conclusion) else none

/-- Index the context once. Inserting from right to left preserves the first
entry even when the arity list contains a duplicate. -/
def indexArities (table : ArityTable) : Std.HashMap String Nat :=
  table.foldr (fun (name, count) index => index.insert name count) {}

def indexedArity (index : Std.HashMap String Nat) (name : String) (count : Nat) : Bool :=
  index[name]? == some count

structure Dag.Checked (ctx : Context) (arity : String → Nat → Bool) where
  formulas : Array Formula := #[]
  facts : CheckedFacts ctx arity := {}

def DagNode.factKey : DagNode → Option FactKey
  | ⟨.axiom, f, [], none⟩ => some ⟨.axiom, f⟩
  | ⟨.theorem, f, [], none⟩ => some ⟨.theorem, f⟩
  | _ => none

def Dag.checkCachedNode (ctx : Context) (arity : String → Nat → Bool)
    (prior : Dag.Checked ctx arity) (node : DagNode) : Option (Dag.Checked ctx arity) := do
  match node.factKey with
  | some key => return ⟨prior.formulas.push node.conclusion, ← prior.facts.ensure key⟩
  | none => return { prior with formulas := ← checkNode ctx arity prior.formulas node }

/-- Use the supplied formulas as initial premise slots. Every graph node
still checks in `ctx`, including explicit theorem and axiom leaves. -/
def Dag.checkFromWithArity (ctx : Context) (arity : String → Nat → Bool)
    (inputs : Array Formula) (dag : Dag) : Option (List Formula) := do
  let proven ← dag.nodes.toList.foldlM (checkCachedNode ctx arity) ⟨inputs, {}⟩
  dag.roots.mapM fun index => proven.formulas[index]?

def Dag.checkWithArity (ctx : Context) (arity : String → Nat → Bool)
    (dag : Dag) : Option (List Formula) :=
  dag.checkFromWithArity ctx arity #[]

def Dag.checkFrom (ctx : Context) (inputs : Array Formula) (dag : Dag) : Option (List Formula) :=
  dag.checkFromWithArity ctx (indexedArity (indexArities ctx.arities)) inputs

/-- Check every node against the validated prefix and cache exact fact receipts
within this graph. Missing or forward references have no entry in the prefix. -/
def Dag.check (ctx : Context) (dag : Dag) : Option (List Formula) :=
  dag.checkFrom ctx #[]

end Silmaril.Milawa.Level2
