module

public import Silmaril.Logic.Milawa.Level4.Generated.Defs
public import Silmaril.Logic.Milawa.Level4.ClauseCompiler.Defs
public import Silmaril.Logic.Milawa.Level4.RewriteTrace.Defs

public section

namespace Silmaril.Milawa.Level4

open Level2 (DagNode)
open Level3 (Nodes appendNode)

private inductive Native where
  | standardize | doubleNegative | obvious | equalByArgs | disjoinedEqualByArgs | inverseClause

private def native : String → Option Native
  | "CLAUSE.STANDARDIZE-NEGATIVE-TERM-BLDR" => some .standardize
  | "CLAUSE.STANDARDIZE-DOUBLE-NEGATIVE-TERM-BLDR" => some .doubleNegative
  | "CLAUSE.OBVIOUS-TERM-BLDR" => some .obvious
  | "BUILD.EQUAL-BY-ARGS" => some .equalByArgs
  | "BUILD.DISJOINED-EQUAL-BY-ARGS" => some .disjoinedEqualByArgs
  | "CLAUSE.PROVE-ARBITRARY-FORMULA-FROM-ITS-CLAUSE" => some .inverseClause
  | _ => none

private def schemas : Std.HashMap String Level3.Schema :=
  Std.HashMap.ofList (generatedSchemas.map fun rule => (rule.name, rule))

def inDispatcher (name : String) : Bool :=
  (dispatcher.lookup name).isSome

def hasMethod (name : String) : Bool :=
  inDispatcher name && ((native name).isSome || schemas.contains name || (Rewrite.variant name).isSome)

private inductive Negative where
  | not | conditional | binary (name : String) (nilOnLeft : Bool)

private def negativeTerm : Term → Option (Negative × Term)
  | .call "NOT" (.cons arg .nil) => some (.not, arg)
  | .call "IF" (.cons arg (.cons yes (.cons no .nil))) =>
    if yes = nilTerm ∧ no = trueTerm then some (.conditional, arg) else none
  | .call name (.cons lhs (.cons rhs .nil)) =>
    if name == "EQUAL" || name == "IFF" then
      if lhs = nilTerm then some (.binary name true, rhs)
      else if rhs = nilTerm then some (.binary name false, lhs)
      else none
    else none
  | _ => none

def negativeGuts (term : Term) : Option Term := (negativeTerm term).map Prod.snd

private def equalTruth (lhs rhs : Term) : Formula :=
  .pequal (applyTerm "EQUAL" [lhs, rhs]) trueTerm

private def under (left : Option Formula) (claim : Formula) : Formula :=
  left.elim claim (fun p => .por p claim)

private def argEqualities (claim : Formula) : Option (Term × Term × List (Term × Term)) := do
  let .pequal (.call "EQUAL" (.cons lhs (.cons rhs .nil))) truth := claim | none
  let .call f args := lhs | none
  let .call g args' := rhs | none
  if truth = trueTerm ∧ f = g ∧ args.length = args'.length then
    some (lhs, rhs, args.toList.zip args'.toList)
  else none

private def obviousTerm (arg : Term) : Bool :=
  match negativeTerm arg, arg with
  | some (_, guts), _ => guts == nilTerm
  | none, .quote value => value != .nil
  | _, _ => false

private def Native.guard (arity : String → Nat → Bool) (claim : Formula)
    (premises : List Formula) : Native → Bool
  | .inverseClause => ClauseCompiler.guard claim premises
  | .standardize =>
    match claim, premises with
    | .pequal lhs rhs, [] =>
      lhs.wellFormed arity && ((negativeTerm lhs).map (fun (_, arg) => notTerm arg)) == some rhs
    | _, _ => false
  | .doubleNegative =>
    match claim, premises with
    | .pequal lhs rhs, [] =>
      lhs.wellFormed arity && (do
        let (_, first) ← negativeTerm lhs
        let (_, second) ← negativeTerm first
        pure (notTerm (notTerm second))) == some rhs
    | _, _ => false
  | .obvious =>
    match claim, premises with
    | .pnot (.pequal lhs rhs), [] => rhs == nilTerm && obviousTerm lhs && lhs.wellFormed arity
    | _, _ => false
  | .equalByArgs =>
    claim.wellFormed arity && (argEqualities claim).any (fun (_, _, pairs) =>
      premises == pairs.map (fun (lhs, rhs) => equalTruth lhs rhs))
  | .disjoinedEqualByArgs =>
    match claim with
    | .por p f =>
      claim.wellFormed arity && (argEqualities f).any (fun (_, _, pairs) =>
        premises == pairs.map (fun (lhs, rhs) => .por p (equalTruth lhs rhs)))
    | _ => false

def guard (arity : String → Nat → Bool) (name : String) (claim : Formula)
    (premises : List Formula) (sigma : Option Substitution) : Bool :=
  if !inDispatcher name || sigma.isSome then false
  else match native name with
    | some rule => rule.guard arity claim premises
    | none => ((schemas[name]?).bind (fun schema =>
        schema.matchStep arity claim premises none)).isSome

private def step (nodes : Nodes) (name : String) (claim : Formula) (inputs : List Nat) :
    Nat × Nodes :=
  appendNode nodes (.unsupported name) claim inputs

private def standardizeRecipe (lhs : Term) (shape : Negative) (arg : Term) (nodes : Nodes) : Nat × Nodes :=
  let rhs := notTerm arg
  match shape with
  | .not => step nodes "BUILD.REFLEXIVITY" (.pequal lhs rhs) []
  | .conditional =>
    let (leaf, nodes) := appendNode nodes .axiom definitionOfNot []
    let templateVar := Term.var "X"
    let conditional := applyTerm "IF" [templateVar, nilTerm, trueTerm]
    let (swapped, nodes) := step nodes "BUILD.COMMUTE-PEQUAL" (.pequal conditional (notTerm templateVar)) [leaf]
    appendNode nodes .instantiation (.pequal lhs rhs) [swapped] (some [("X", arg)])
  | .binary name nilOnLeft =>
    let (leaf, nodes) := appendNode nodes .theorem (standardizeNil name nilOnLeft) []
    appendNode nodes .instantiation (.pequal lhs rhs) [leaf] (some [("X", arg)])

private def congruenceChain (args : List Formula) (claim : Formula)
    (base : Nat) (proofs : List Nat) (left : Option Formula) (nodes : Nodes) : Nat × Nodes := Id.run do
  let tails := args.scanr (fun equality rest => .por (.pnot equality) rest) claim
  let mut current := base
  let mut built := nodes
  for (proof, tail) in proofs.zip (tails.drop 1) do
    let rule := if left.isSome then "BUILD.DISJOINED-MODUS-PONENS" else "BUILD.MODUS-PONENS"
    let (child, next) := step built rule (under left tail) [proof, current]
    current := child
    built := next
  return (current, built)

private def equalByArgsRecipe (left : Option Formula) (lhs rhs : Term)
    (pairs : List (Term × Term)) (inputs : List Nat) (nodes : Nodes) : Nat × Nodes := Id.run do
  let equalities := pairs.map (fun (a, b) => Formula.pequal a b)
  let claim := Formula.pequal lhs rhs
  let chain := equalities.foldr (fun equality rest => .por (.pnot equality) rest) claim
  let (base, built) := appendNode nodes .functionalEquality chain []
  let (base, built) := match left with
    | some p => appendNode built .expansion (.por p chain) [base]
    | none => (base, built)
  let rule := if left.isSome then "BUILD.DISJOINED-PEQUAL-FROM-EQUAL" else "BUILD.PEQUAL-FROM-EQUAL"
  let (ordered, built) := (inputs.zip equalities).foldl (init := ([], built))
    fun (refs, graph) (index, equality) =>
      let (proof, next) := step graph rule (under left equality) [index]
      (proof :: refs, next)
  let (pos, built) := congruenceChain equalities claim base ordered.reverse left built
  let result := if left.isSome then "BUILD.DISJOINED-EQUAL-FROM-PEQUAL" else "BUILD.EQUAL-FROM-PEQUAL"
  return step built result (under left (equalTruth lhs rhs)) [pos]

private def Native.recipe (rule : Native) (claim : Formula)
    (inputs : List Nat) (nodes : Nodes) : Option (Nat × Nodes) := do
  match rule, claim with
  | .inverseClause, _ => do
    let [child] := inputs | none
    pure (ClauseCompiler.lower claim child nodes)
  | .standardize, .pequal lhs _ => do
    let (shape, arg) ← negativeTerm lhs
    pure (standardizeRecipe lhs shape arg nodes)
  | .doubleNegative, .pequal lhs rhs => do
    let (outer, arg) ← negativeTerm lhs
    let (inner, arg') ← negativeTerm arg
    let (first, nodes) := standardizeRecipe lhs outer arg nodes
    let (second, nodes) := standardizeRecipe arg inner arg' nodes
    let chain := Formula.por (.pnot (.pequal arg (notTerm arg'))) (.pequal (notTerm arg) rhs)
    let (func, nodes) := appendNode nodes .functionalEquality chain []
    let (applied, nodes) := step nodes "BUILD.MODUS-PONENS" (.pequal (notTerm arg) rhs) [second, func]
    pure (step nodes "BUILD.TRANSITIVITY-OF-PEQUAL" claim [first, applied])
  | .obvious, .pnot (.pequal lhs _) =>
    match negativeTerm lhs with
    | none => pure (step nodes "BUILD.NOT-PEQUAL-CONSTANTS" claim [])
    | some (shape, arg) =>
      let (normalized, nodes) := standardizeRecipe lhs shape arg nodes
      let (leaf, nodes) := appendNode nodes .axiom definitionOfNot []
      let (reduced, nodes) := appendNode nodes .instantiation
        (.pequal (notTerm nilTerm) (applyTerm "IF" [nilTerm, nilTerm, trueTerm]))
        [leaf] (some [("X", nilTerm)])
      let (redux, nodes) := appendNode nodes .theorem ifReduxNil []
      let (eval, nodes) := appendNode nodes .instantiation
        (.pequal (applyTerm "IF" [nilTerm, nilTerm, trueTerm]) trueTerm) [redux]
        (some [("Y", nilTerm), ("Z", trueTerm)])
      let (truth, nodes) := step nodes "BUILD.TRANSITIVITY-OF-PEQUAL"
        (.pequal (notTerm nilTerm) trueTerm) [reduced, eval]
      let (original, nodes) := step nodes "BUILD.TRANSITIVITY-OF-PEQUAL"
        (.pequal lhs trueTerm) [normalized, truth]
      pure (step nodes "BUILD.NOT-NIL-FROM-T" claim [original])
  | .equalByArgs, f => do
    let (lhs, rhs, pairs) ← argEqualities f
    pure (equalByArgsRecipe none lhs rhs pairs inputs nodes)
  | .disjoinedEqualByArgs, .por p f => do
    let (lhs, rhs, pairs) ← argEqualities f
    pure (equalByArgsRecipe (some p) lhs rhs pairs inputs nodes)
  | _, _ => none

private structure Lowered where
  indices : Array Nat := #[]
  nodes : Nodes := #[]
  extras : Array Level3.Extra := #[]

private def lowerStep (arity : String → Nat → Bool) (built : Lowered)
    (entry : DagNode × Level3.Extra) : Option Lowered := do
  let (node, payload) := entry
  let ⟨indices, prior, payloads⟩ := built
  let premises ← node.premises.mapM (fun index => indices[index]?)
  let tag := match node.method with
    | .unsupported name => name
    | _ => ""
  if inDispatcher tag then
    if node.extras.isSome then none else
      -- Keep only the old size while the recipe takes ownership of the array.
      let oldSize := prior.size
      let (index, nodes) ← match Rewrite.variant tag, payload with
        | some variant, .rewrite trace =>
          Rewrite.lower arity variant trace node.conclusion premises prior
        | none, .none =>
          match native tag with
          | some rule => do
            let claims ← premises.mapM (fun i => (prior[i]?).map DagNode.conclusion)
            if rule.guard arity node.conclusion claims then rule.recipe node.conclusion premises prior
            else none
          | none => do
            let schema ← schemas[tag]?
            Level3.Schema.lower schemas arity (generatedSchemas.length + 1) schema node.conclusion
              premises none prior
        | _, _ => none
      if (nodes[index]?).map DagNode.conclusion = some node.conclusion then
        let extras := payloads ++ Array.replicate (nodes.size - oldSize) .none
        some ⟨indices.push index, nodes, extras⟩
      else none
  else
    let (index, nodes) := appendNode prior node.method node.conclusion premises node.extras
    some ⟨indices.push index, nodes, payloads.push payload⟩

def lower (ctx : Context) (input : Level3.Proof) : Option Level3.Proof := do
  if input.dag.nodes.size != input.extras.size then none else
    let table := Level2.indexArities ctx.arities
    let entries := input.dag.nodes.toList.zip input.extras.toList
    let built ← entries.foldlM (lowerStep (Level2.indexedArity table)) {}
    let roots ← input.dag.roots.mapM (fun i => built.indices[i]?)
    pure ⟨⟨built.nodes, roots⟩, built.extras⟩

/-- Check the lowered graph with Level 3 and compare every returned root to its source claim. -/
@[expose] def check (ctx : Context) (input : Level3.Proof) : Option (List Formula) := do
  let claims ← input.dag.claims
  let emitted ← lower ctx input
  let results ← Level3.check ctx emitted
  if claims = results then some results else none

end Silmaril.Milawa.Level4
