module

public import Silmaril.Logic.Milawa.Level2.Defs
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
  if node.check ctx arity premises then some (prior.push node.conclusion) else none

/-- Index the context once. Inserting from right to left preserves the first
entry even when the arity list contains a duplicate. -/
def indexArities (table : ArityTable) : Std.HashMap String Nat :=
  table.foldr (fun (name, count) index => index.insert name count) {}

def indexedArity (index : Std.HashMap String Nat) (name : String) (count : Nat) : Bool :=
  index[name]? == some count

/-- Check each node in order, storing only the exact formulas it proves. A missing or
forward reference has no formula in the validated prefix. -/
def Dag.check (ctx : Context) (dag : Dag) : Option (List Formula) := do
  let index := indexArities ctx.arities
  let proven ← dag.nodes.toList.foldlM (checkNode ctx (indexedArity index)) (#[] : Array Formula)
  dag.roots.mapM fun index => proven[index]?

end Silmaril.Milawa.Level2
