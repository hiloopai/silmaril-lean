module

public import Silmaril.Logic.Milawa.Level2.Dag.Defs

public section

namespace Silmaril.Milawa.Level3

open Level2 (DagNode)

inductive TermPattern where
  | hole (name : String)
  | literal (term : Term)
  | call (name : String) (args : List TermPattern)

inductive FormulaPattern where
  | hole (name : String)
  | equal (lhs rhs : TermPattern)
  | neg (arg : FormulaPattern)
  | or (lhs rhs : FormulaPattern)

structure Bindings where
  terms : List (String × Term) := []
  formulas : List (String × Formula) := []

private def bindExact {α : Type} [DecidableEq α] (name : String) (value : α)
    (bindings : List (String × α)) : Option (List (String × α)) :=
  match bindings.lookup name with
  | none => some ((name, value) :: bindings)
  | some previous => if value = previous then some bindings else none

mutual
  private def matchTerm (bs : Bindings) : TermPattern → Term → Option Bindings
    | .hole name, t => do return { bs with terms := ← bindExact name t bs.terms }
    | .literal expected, t => if t = expected then some bs else none
    | .call expected patterns, .call name args =>
      if name = expected then matchTerms bs patterns args else none
    | _, _ => none

  private def matchTerms (bs : Bindings) : List TermPattern → Arguments → Option Bindings
    | [], .nil => some bs
    | p :: ps, .cons arg args => do matchTerms (← matchTerm bs p arg) ps args
    | _, _ => none
end

private def matchFormula (bs : Bindings) : FormulaPattern → Formula → Option Bindings
  | .hole name, f => do return { bs with formulas := ← bindExact name f bs.formulas }
  | .equal l r, .pequal a b => do matchTerm (← matchTerm bs l a) r b
  | .neg pattern, .pnot arg => matchFormula bs pattern arg
  | .or l r, .por a b => do matchFormula (← matchFormula bs l a) r b
  | _, _ => none

private def matchFormulas (bs : Bindings) : List FormulaPattern → List Formula → Option Bindings
  | [], [] => some bs
  | p :: ps, f :: fs => do matchFormulas (← matchFormula bs p f) ps fs
  | _, _ => none

mutual
  private def TermPattern.instantiate (bs : Bindings) : TermPattern → Option Term
    | .hole name => bs.terms.lookup name
    | .literal term => some term
    | .call name args => return .call name (← instantiateArgs bs args)

  private def TermPattern.instantiateArgs (bs : Bindings) : List TermPattern → Option Arguments
    | [] => some .nil
    | a :: as => return .cons (← a.instantiate bs) (← instantiateArgs bs as)
end

private def FormulaPattern.instantiate (bs : Bindings) : FormulaPattern → Option Formula
  | .hole name => bs.formulas.lookup name
  | .equal lhs rhs => return .pequal (← lhs.instantiate bs) (← rhs.instantiate bs)
  | .neg arg => return .pnot (← arg.instantiate bs)
  | .or lhs rhs => return .por (← lhs.instantiate bs) (← rhs.instantiate bs)

inductive Guard where
  | constant (term : TermPattern)
  | nonNilConstant (term : TermPattern)
  | distinct (lhs rhs : TermPattern)

private def Guard.check (bs : Bindings) : Guard → Bool
  | .constant term =>
    match term.instantiate bs with
    | some (.quote _) => true
    | _ => false
  | .nonNilConstant term =>
    match term.instantiate bs with
    | some (.quote value) => value != .nil
    | _ => false
  | .distinct lhs rhs =>
    match lhs.instantiate bs, rhs.instantiate bs with
    | some a, some b => a != b
    | _, _ => false

inductive Action where
  | reuse (index : Nat)
  | step (method : String) (premises : List Nat)
      (sigma : Option (List (String × TermPattern)) := none)

structure Line where
  formula : FormulaPattern
  action : Action

structure Schema where
  name : String
  result : FormulaPattern
  premises : List FormulaPattern
  terms : List TermPattern
  formulas : List FormulaPattern
  guards : List Guard
  recipe : List Line

/-- Match the source derivation's result and ordered proof inputs. The source
checks arities on explicit term and formula arguments. Recipe validation checks
the arities of all generated conclusions independently. -/
def Schema.matchStep (schema : Schema) (arity : String → Nat → Bool) (result : Formula)
    (claims : List Formula) (extras : Option Substitution) : Option Bindings := do
  if extras.isSome then none else
    let bindings ← matchFormulas (← matchFormula {} schema.result result) schema.premises claims
    let terms ← schema.terms.mapM (TermPattern.instantiate bindings)
    let formulas ← schema.formulas.mapM (FormulaPattern.instantiate bindings)
    if terms.all (Term.wellFormed arity) && formulas.all (Formula.wellFormed arity) &&
        schema.guards.all (Guard.check bindings) then some bindings else none

abbrev Nodes := Array DagNode

def appendNode (nodes : Nodes) (method : Method) (result : Formula) (premises : List Nat)
    (extras : Option Substitution := none) : Nat × Nodes :=
  (nodes.size, nodes.push ⟨method, result, premises, extras⟩)

private def basisMethod : String → Method
  | "BUILD.AXIOM" => .axiom
  | "BUILD.THEOREM" => .theorem
  | "BUILD.INSTANTIATION" => .instantiation
  | "BUILD.EXPANSION" => .expansion
  | "BUILD.ASSOCIATIVITY" => .associativity
  | "BUILD.CUT" => .cut
  | "BUILD.CONTRACTION" => .contraction
  | "BUILD.BASE-EVAL" => .baseEval
  | "BUILD.PROPOSITIONAL-SCHEMA" => .propositionalSchema
  | "BUILD.FUNCTIONAL-EQUALITY" => .functionalEquality
  | name => .unsupported name

/-- Lower the (finite, acyclic in the generated table) named recipe calls.
All emitted nodes are subsequently checked by the existing Level 2 DAG checker. -/
def Schema.lower (schemas : Std.HashMap String Schema) (arity : String → Nat → Bool) :
    Nat → Schema → Formula → List Nat → Option Substitution → Nodes → Option (Nat × Nodes)
  | 0, _, _, _, _, _ => none
  | fuel + 1, schema, conclusion, inputs, extras, nodes => do
    let claims ← inputs.mapM (fun index => (nodes[index]?).map DagNode.conclusion)
    let bs ← schema.matchStep arity conclusion claims extras
    let (lines, next) ← schema.recipe.foldlM (init := (inputs.toArray, nodes))
      fun (refs, built) line => do
        let f ← line.formula.instantiate bs
        let step ← match line.action with
          | .reuse index => do
            let ref ← refs[index]?
            pure (ref, built)
          | .step name operands sigma => do
            let premises ← operands.mapM (fun index => refs[index]?)
            let sigma ← sigma.mapM (List.mapM (fun (name, term) =>
              return (name, ← term.instantiate bs)))
            match schemas[name]? with
            | some called => lower schemas arity fuel called f premises sigma built
            | none => some (appendNode built (basisMethod name) f premises sigma)
        let (index, after) := step
        if (after[index]?).map DagNode.conclusion != some f then none else
          some (refs.push index, after)
    let result ← lines.back?
    if (next[result]?).map DagNode.conclusion = some conclusion then some (result, next) else none

end Silmaril.Milawa.Level3
