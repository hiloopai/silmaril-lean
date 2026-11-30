module

public import Silmaril.Logic.Milawa.Level3.Generated.Defs
public import Silmaril.Logic.Milawa.Level3.Variadic.Defs

public section

namespace Silmaril.Milawa.Level3

open Level2 (Dag DagNode)

inductive Rule where
  | reflexivity
  | commutePequal
  | disjoinedCommutePequal
  | commuteNotPequal
  | disjoinedCommuteNotPequal
  deriving DecidableEq, Repr

def Rule.name : Rule → String
  | .reflexivity => "BUILD.REFLEXIVITY"
  | .commutePequal => "BUILD.COMMUTE-PEQUAL"
  | .disjoinedCommutePequal => "BUILD.DISJOINED-COMMUTE-PEQUAL"
  | .commuteNotPequal => "BUILD.COMMUTE-NOT-PEQUAL"
  | .disjoinedCommuteNotPequal => "BUILD.DISJOINED-COMMUTE-NOT-PEQUAL"

def rules : List Rule :=
  [.reflexivity, .commutePequal, .disjoinedCommutePequal, .commuteNotPequal,
    .disjoinedCommuteNotPequal]

def findRule (name : String) : Option Rule :=
  rules.find? (fun rule => rule.name == name)

/-- The 56 additional source methods in dispatcher order. -/
def dispatcher : List String :=
  [
    "BUILD.MODUS-PONENS-LIST",
    "BUILD.DISJOINED-MODUS-PONENS-LIST",
    "BUILD.GENERIC-SUBSET",
    "BUILD.MULTI-ASSOC-EXPANSION",
    "CLAUSE.AUX-DISJOINED-UPDATE-CLAUSE-TWIDDLE",
    "BUILD.REFLEXIVITY",
    "BUILD.COMMUTE-PEQUAL",
    "BUILD.DISJOINED-COMMUTE-PEQUAL",
    "BUILD.COMMUTE-NOT-PEQUAL",
    "BUILD.DISJOINED-COMMUTE-NOT-PEQUAL",
    "BUILD.SUBSTITUTE-INTO-NOT-PEQUAL",
    "BUILD.DISJOINED-SUBSTITUTE-INTO-NOT-PEQUAL",
    "BUILD.TRANSITIVITY-OF-PEQUAL",
    "BUILD.DISJOINED-TRANSITIVITY-OF-PEQUAL",
    "BUILD.NOT-NIL-FROM-T",
    "BUILD.DISJOINED-NOT-NIL-FROM-T",
    "BUILD.NOT-T-FROM-NIL",
    "BUILD.DISJOINED-NOT-T-FROM-NIL",
    "BUILD.EQUAL-REFLEXIVITY",
    "BUILD.EQUAL-T-FROM-NOT-NIL",
    "BUILD.DISJOINED-EQUAL-T-FROM-NOT-NIL",
    "BUILD.EQUAL-NIL-FROM-NOT-T",
    "BUILD.DISJOINED-EQUAL-NIL-FROM-NOT-T",
    "BUILD.PEQUAL-FROM-EQUAL",
    "BUILD.DISJOINED-PEQUAL-FROM-EQUAL",
    "BUILD.NOT-EQUAL-FROM-NOT-PEQUAL",
    "BUILD.DISJOINED-NOT-EQUAL-FROM-NOT-PEQUAL",
    "BUILD.COMMUTE-EQUAL",
    "BUILD.DISJOINED-COMMUTE-EQUAL",
    "BUILD.EQUAL-FROM-PEQUAL",
    "BUILD.DISJOINED-EQUAL-FROM-PEQUAL",
    "BUILD.NOT-PEQUAL-FROM-NOT-EQUAL",
    "BUILD.DISJOINED-NOT-PEQUAL-FROM-NOT-EQUAL",
    "BUILD.TRANSITIVITY-OF-EQUAL",
    "BUILD.DISJOINED-TRANSITIVITY-OF-EQUAL",
    "BUILD.NOT-PEQUAL-CONSTANTS",
    "BUILD.IF-WHEN-NOT-NIL",
    "BUILD.IF-WHEN-NIL",
    "BUILD.IFF-T-FROM-NOT-PEQUAL-NIL",
    "BUILD.DISJOINED-IFF-T-FROM-NOT-PEQUAL-NIL",
    "BUILD.NOT-PEQUAL-NIL-FROM-IFF-T",
    "BUILD.DISJOINED-NOT-PEQUAL-NIL-FROM-IFF-T",
    "BUILD.IFF-T-FROM-NOT-NIL",
    "BUILD.DISJOINED-IFF-T-FROM-NOT-NIL",
    "BUILD.IFF-REFLEXIVITY",
    "BUILD.COMMUTE-IFF",
    "BUILD.DISJOINED-COMMUTE-IFF",
    "BUILD.TRANSITIVITY-OF-IFF",
    "BUILD.DISJOINED-TRANSITIVITY-OF-IFF",
    "BUILD.IFF-FROM-PEQUAL",
    "BUILD.DISJOINED-IFF-FROM-PEQUAL",
    "BUILD.IFF-FROM-EQUAL",
    "BUILD.DISJOINED-IFF-FROM-EQUAL",
    "BUILD.DISJOINED-NEGATIVE-LIT-FROM-PEQUAL-NIL",
    "BUILD.DISJOINED-PEQUAL-NIL-FROM-NEGATIVE-LIT",
    "BUILD.DISJOINED-IFF-WHEN-NOT-NIL"
  ]

def reflexivityAxiom : Formula := .pequal (.var "X") (.var "X")

def pequalCommutativity : Formula :=
  .por (.pnot (.pequal (.var "X") (.var "Y"))) (.pequal (.var "Y") (.var "X"))

private def Rule.negative (rule : Rule) : Bool :=
  rule == .commuteNotPequal || rule == .disjoinedCommuteNotPequal

private def Rule.disjoined (rule : Rule) : Bool :=
  rule == .disjoinedCommutePequal || rule == .disjoinedCommuteNotPequal

private structure Commute where
  left : Term
  right : Term
  disjunct : Option Formula

private def signedEquality (negative : Bool) (left right : Term) : Formula :=
  if negative then .pnot (.pequal left right) else .pequal left right

private def withDisjunct (disjunct : Option Formula) (f : Formula) : Formula :=
  match disjunct with
  | none => f
  | some p => .por p f

private def Rule.commutation (rule : Rule) (premise : Formula) : Option Commute := do
  let (disjunct, equation) ←
    if rule.disjoined then
      match premise with
      | .por p f => some (some p, f)
      | _ => none
    else some (none, premise)
  match rule.negative, equation with
  | false, .pequal a b | true, .pnot (.pequal a b) => some ⟨a, b, disjunct⟩
  | _, _ => none

private def Rule.commuteGuard (rule : Rule) (result : Formula) (premise : Formula) :
    Option Commute := do
  let terms ← rule.commutation premise
  if result = withDisjunct terms.disjunct (signedEquality rule.negative terms.right terms.left)
  then some terms else none

/-- Direct guards on the typed appeal grammar. Premise checking belongs to graph replay. -/
def Rule.guard (rule : Rule) (arity : String → Nat → Bool) (result : Formula)
    (premises : List Formula) (extras : Option Substitution) : Bool :=
  !extras.isSome &&
  match rule, result, premises with
  | .reflexivity, .pequal left right, [] => left == right && left.wellFormed arity
  | .reflexivity, _, _ => false
  | rule, result, [premise] => (rule.commuteGuard result premise).isSome
  | _, _, _ => false

private def reflexivityRecipe (a : Term) (nodes : Nodes) : Nat × Nodes :=
  let (leaf, nodes) := appendNode nodes .axiom reflexivityAxiom []
  appendNode nodes .instantiation (.pequal a a) [leaf] (some [("X", a)])

private def commuteRecipe (rule : Rule) (terms : Commute) (child : Nat) (nodes : Nodes) :
    Nat × Nodes :=
  let a := terms.left
  let b := terms.right
  let positive := !rule.negative
  if positive && a == b then
    let (result, nodes) := reflexivityRecipe a nodes
    match terms.disjunct with
    | none => (result, nodes)
    | some p => appendNode nodes .expansion (.por p (.pequal a a)) [result]
  else
    let (premise, nodes) := appendNode nodes .theorem pequalCommutativity []
    let (premise, nodes) :=
      if positive then (premise, nodes)
      else appendNode nodes .commuteOr
        (.por (.pequal (.var "Y") (.var "X")) (.pnot (.pequal (.var "X") (.var "Y")))) [premise]
    let sigma := if positive then [("X", a), ("Y", b)] else [("X", b), ("Y", a)]
    let antecedent := if positive then .pnot (.pequal a b) else .pequal a b
    let conclusion := signedEquality rule.negative b a
    let implication := Formula.por antecedent conclusion
    let (inst, nodes) := appendNode nodes .instantiation implication [premise] (some sigma)
    let (method, inst, nodes) :=
      match terms.disjunct with
      | none => (if positive then "BUILD.MODUS-PONENS" else "BUILD.MODUS-PONENS-2", inst, nodes)
      | some p =>
        let (inst, nodes) := appendNode nodes .expansion (.por p implication) [inst]
        (if positive then "BUILD.DISJOINED-MODUS-PONENS" else "BUILD.DISJOINED-MODUS-PONENS-2",
          inst, nodes)
    appendNode nodes (.unsupported method) (withDisjunct terms.disjunct conclusion) [child, inst]

private def Rule.lower (rule : Rule) (ctx : Context) (node : DagNode)
    (premises : List Nat) (nodes : Nodes) : Option (Nat × Nodes) := do
  let claims ← premises.mapM (fun i => (nodes[i]?).map DagNode.conclusion)
  if !rule.guard (fun name n => ctx.arities.lookup name == some n) node.conclusion claims node.extras
  then none else
    match rule, node.conclusion, premises, claims with
    | .reflexivity, .pequal a _, [], [] => some (reflexivityRecipe a nodes)
    | rule, _, [child], [claim] =>
      return commuteRecipe rule (← rule.commutation claim) child nodes
    | _, _, _, _ => none

private def schemas : Std.HashMap String Schema :=
  Std.HashMap.ofList (generatedSchemas.map fun schema => (schema.name, schema))

def hasMethod (name : String) : Bool :=
  dispatcher.contains name && (schemas.contains name || (variadic name).isSome)

def guard (arity : String → Nat → Bool) (name : String) (result : Formula)
    (claims : List Formula) (sigma : Option Substitution) (extras : Extra) : Bool :=
  if !dispatcher.contains name then false else
    match variadic name, extras with
    | some rule, extras => sigma.isNone && rule.guard arity result claims extras
    | none, .none =>
      match findRule name with
      | some rule => rule.guard arity result claims sigma
      | none => ((schemas[name]?).bind fun schema =>
          schema.matchStep arity result claims sigma).isSome
    | _, _ => false

/-- The extra payload is indexed by the exact source graph node. -/
structure Proof where
  dag : Dag
  extras : Array Extra

def Proof.ofDag (dag : Dag) : Proof :=
  ⟨dag, Array.replicate dag.nodes.size .none⟩

private def lowerNode (ctx : Context) (arity : String → Nat → Bool)
    (prior : Array Nat × Nodes) (entry : DagNode × Extra) : Option (Array Nat × Nodes) := do
  let (node, extras) := entry
  let (indices, nodes) := prior
  let premises ← node.premises.mapM fun index => indices[index]?
  let next ← match node.method with
    | .unsupported name =>
      if dispatcher.contains name then
        match variadic name, extras with
        | some rule, extras =>
          if node.extras.isSome then none else rule.lower arity node.conclusion premises extras nodes
        | none, .none =>
          match findRule name with
          | some rule => rule.lower ctx node premises nodes
          | none => do
            let schema ← schemas[name]?
            Schema.lower schemas arity (generatedSchemas.length + 1) schema
              node.conclusion premises node.extras nodes
        | _, _ => none
      else
        match extras with
        | .none => some (appendNode nodes node.method node.conclusion premises node.extras)
        | _ => none
    | _ => match extras with
      | .none => some (appendNode nodes node.method node.conclusion premises node.extras)
      | _ => none
  let (result, after) := next
  if (after[result]?).map DagNode.conclusion != some node.conclusion then none else
    some (indices.push result, after)

def lower (ctx : Context) (proof : Proof) : Option Dag := do
  if proof.dag.nodes.size != proof.extras.size then none else
    let index := Level2.indexArities ctx.arities
    let entries := proof.dag.nodes.toList.zip proof.extras.toList
    let (indices, nodes) ← entries.foldlM (lowerNode ctx (Level2.indexedArity index)) (#[], #[])
    return ⟨nodes, ← proof.dag.roots.mapM (fun i => indices[i]?)⟩

/-- Check each emitted step and require the exact ordered source root conclusions. -/
@[expose] def check (ctx : Context) (proof : Proof) : Option (List Formula) := do
  let claims ← proof.dag.claims
  let result ← (← lower ctx proof).check ctx
  if result = claims then some result else none

end Silmaril.Milawa.Level3
