module

public import Silmaril.Logic.Milawa.Level11.Split.Level7.Defs
public import Silmaril.Logic.Milawa.Level11.Rewrite.Unconditional.Defs
public import Silmaril.Logic.Milawa.Level11.Rewrite.Conditional.TacticPlan.Defs

/-! Typed records and the supported strategy recurrence of TACTIC.WATERFALL. -/

@[expose] public section

namespace Silmaril.Milawa.Level11.Waterfall

/-- A cons spine's final atom is part of the record compared by WATERFALL. -/
inductive Atom where
  | symbol (name : String)
  | nat (value : Nat)
  deriving DecidableEq, Repr

open Rewrite.Unconditional (FirstMode)
open Rewrite.Conditional (Plan)

structure UrewriteRecord where
  theoryName : String
  mode : FirstMode
  deriving DecidableEq, Repr

mutual
  inductive Waterstep where
    | node (method : String) (clause : Clause) (extras : Object) (substeps : Forest)
    | urewrite (clause : Clause) (extras : UrewriteRecord) (substeps : Forest)
    | crewrite (plan : Level10.Live.Plan) (substeps : Forest)
    | short (method : String) (clause : Clause) (cdrAtom : Atom)
    deriving DecidableEq, Repr

  inductive Forest where
    | endAt (atom : Atom)
    | cons (head : Waterstep) (tail : Forest)
    deriving DecidableEq, Repr
end

def Forest.nil : Forest := .endAt (.symbol "NIL")

def Waterstep.method : Waterstep → String
  | .node method _ _ _ | .short method _ _ => method
  | .urewrite .. => "UREWRITE"
  | .crewrite .. => "CREWRITE"

def Waterstep.clause : Waterstep → Clause
  | .node _ clause _ _ | .urewrite clause _ _ | .short _ clause _ => clause

  | .crewrite plan _ => plan.fields.original

def Forest.roots : Forest → Goals
  | .endAt _ => []
  | .cons head tail => head.clause :: tail.roots

mutual
  def Waterstep.frontier : Waterstep → Goals
    | .node "STOP" clause _ _ | .short "STOP" clause _ => [clause]
    | .node _ _ _ substeps | .urewrite _ _ substeps | .crewrite _ substeps => substeps.frontier
    | .short _ _ _ => []

  def Forest.frontier : Forest → Goals
    | .endAt _ => []
    | .cons head tail => head.frontier ++ tail.frontier
end

mutual
  /-- RW.WATERSTEPP leaves extras uninterpreted and follows the substep cons spine. -/
  def Waterstep.shapeOk : Waterstep → Bool
    | .node _ clause _ substeps | .urewrite clause _ substeps =>
      !clause.isEmpty && clause.all Term.syntaxOk && substeps.shapeOk
    | .crewrite plan substeps =>
      !plan.fields.original.isEmpty && plan.fields.original.all Term.syntaxOk && substeps.shapeOk
    | .short _ clause _ => !clause.isEmpty && clause.all Term.syntaxOk

  def Forest.shapeOk : Forest → Bool
    | .endAt _ => true
    | .cons head tail => head.shapeOk && tail.shapeOk
end

mutual
  /-- RW.WATERSTEP-ATBLP, separate from shape and strategy validation. -/
  def Waterstep.arityOk (ctx : Context) : Waterstep → Bool
    | .node _ clause _ substeps | .urewrite clause _ substeps => clause.all (termAt ctx) && substeps.arityOk ctx
    | .crewrite plan substeps => plan.fields.original.all (termAt ctx) && substeps.arityOk ctx
    | .short _ clause _ => clause.all (termAt ctx)

  def Forest.arityOk (ctx : Context) : Forest → Bool
    | .endAt _ => true
    | .cons head tail => head.arityOk ctx && tail.arityOk ctx
end

mutual
  def Waterstep.forces : Waterstep → List Formula
    | .crewrite plan children => plan.fields.forced ++ children.forces
    | .node _ _ _ children | .urewrite _ _ children => children.forces
    | .short .. => []

  def Forest.forces : Forest → List Formula
    | .endAt _ => []
    | .cons head tail => head.forces ++ tail.forces
end

def decodeBool : Object → Option Bool
  | .symbol "NIL" => some false
  | .symbol "T" => some true
  | _ => none

def encodeBool (value : Bool) : Object := if value then .truth else .nil

def decodeClause (decodeTerm : Object → Option Term) : Object → Option Clause
  | .symbol "NIL" => some []
  | .cons head tail => return (← decodeTerm head) :: (← decodeClause decodeTerm tail)
  | _ => none

mutual
  /-- The source node is ((method . clause) extras . substeps). -/
  def decodeStep (decodeTerm : Object → Option Term) : Object → Option Waterstep
    | .cons (.cons (.symbol method) rawClause) rawTail => do
      let clause ← decodeClause decodeTerm rawClause
      if clause.isEmpty || !clause.all Term.syntaxOk then none else
        match rawTail with
        | .cons extras children =>
          let substeps ← decodeForest decodeTerm children
          match method, extras with
          | "UREWRITE", .cons (.symbol theory) (.cons (.symbol "T") (.cons (.symbol "NIL") (.symbol "NIL"))) =>
            return .urewrite clause ⟨theory, .fast⟩ substeps
          | _, _ => return .node method clause extras substeps
        | .symbol name => some (.short method clause (.symbol name))
        | .nat value => some (.short method clause (.nat value))
    | _ => none

  def decodeForest (decodeTerm : Object → Option Term) : Object → Option Forest
    | .symbol name => some (.endAt (.symbol name))
    | .nat value => some (.endAt (.nat value))
    | .cons head tail => return .cons (← decodeStep decodeTerm head) (← decodeForest decodeTerm tail)
end

structure Extras where
  records : Forest
  theoryName : String
  strategy : Object
  maxDepth : Nat
  worldIndex : Nat
  ufast : Bool
  cfast : Bool

def Extras.decode (decodeTerm : Object → Option Term) : Object → Option Extras
  | .cons records (.cons (.symbol theory) (.cons strategy (.cons (.nat depth)
      (.cons (.nat index) (.cons ufast (.cons cfast (.symbol "NIL"))))))) => do
    return ⟨← decodeForest decodeTerm records, theory, strategy, depth, index,
      ← decodeBool ufast, ← decodeBool cfast⟩
  | _ => none

def splitExtras (options : Split.Options) : Object :=
  .cons (encodeBool options.lift)
    (.cons (.nat options.liftLimit) (.cons (.nat options.splitLimit) .nil))

def decodeSplitExtras : Object → Option Split.Options
  | .cons lift (.cons (.nat liftLimit) (.cons (.nat splitLimit) (.symbol "NIL"))) => do
    return ⟨← decodeBool lift, liftLimit, splitLimit⟩
  | _ => none

def stop (clause : Clause) : Waterstep := .node "STOP" clause .nil .nil

structure Control where
  ctx : Context
  worlds : List World
  world : World
  selection : Rewrite.Unconditional.Selection
  ufast : Bool
  cfast : Bool

def Extras.control (extras : Extras) (ctx : Context) (worlds : List World) (world : World) : Control :=
  ⟨ctx, worlds, world, ⟨extras.theoryName, extras.worldIndex⟩, extras.ufast, extras.cfast⟩

inductive Technique where
  | urewrite
  | conditionalRewrite (restart : Bool)
  | split (lift : Bool)
  | skip

def technique : Object → Technique
  | .symbol "UREWRITE" => .urewrite
  | .symbol "CREWRITE" => .conditionalRewrite true
  | .symbol "CREWRITE-ONCE" => .conditionalRewrite false
  | .symbol "SPLIT" => .split true
  | .symbol "NOLIFT-SPLIT" => .split false
  | _ => .skip

/-- Build the source forest in the input clause order. -/
def runList (onClause : Clause → Option Waterstep) : Goals → Option Forest
  | [] => some .nil
  | head :: tail => return .cons (← onClause head) (← runList onClause tail)

/-- Scan the suffix at a positive depth. Same-depth calls consume its
first entry. Lower-depth calls use the recurrence supplied by `run`. -/
def scan (control : Control) (lower : Object → Clause → Option Waterstep) (strategy : Object) :
    Object → Clause → Option Waterstep
  | .cons action rest, clause =>
    match technique action with
    | .urewrite => do
      let out ← Rewrite.Unconditional.forward control.ctx control.worlds control.selection clause
      if out.result == clause then scan control lower strategy rest clause else
        let child ← lower rest out.result
        return .urewrite clause ⟨control.selection.theoryName, out.mode control.ufast⟩ (.cons child .nil)
    | .conditionalRewrite restart => do
      match ← Rewrite.Conditional.TacticPlan.make control.ctx control.worlds control.selection.worldIndex
          control.selection.theoryName control.cfast clause with
      | .failed _ => scan control lower strategy rest clause
      | .live plan =>
        let goals := Rewrite.Conditional.TacticPlan.children plan
        let next := if restart then lower strategy else scan control lower strategy rest
        let children ← runList next goals
        return .crewrite plan children
    | .split lift =>
      let options : Split.Options := ⟨lift, control.world.liftlimit, control.world.splitlimit⟩
      let split := Split.Level7Adapter.construction options clause
      if split.progress then do
        let children ← runList (lower strategy) split.goals
        return .node "SPLIT" clause (splitExtras options) children
      else scan control lower strategy rest clause
    | .skip => scan control lower strategy rest clause
  | _, clause => some (stop clause)

/-- Zero depth stops before scanning any strategy entry. -/
def run (control : Control) (strategy : Object) : Nat → Object → Clause → Option Waterstep
  | 0, _, clause => some (stop clause)
  | n + 1, steps, clause => scan control (run control strategy n) strategy steps clause

def runForest (control : Control) (strategy : Object) (depth : Nat) (steps : Object)
    (goals : Goals) : Option Forest :=
  runList (run control strategy depth steps) goals

mutual
  /-- The concrete local checks, recursively applied to the produced forest. -/
  def Waterstep.transitionOk (ctx : Context) (worlds : List World) (index : Nat) : Waterstep → Bool
    | .node "STOP" _ extras substeps => extras == .nil && substeps == Forest.nil
    | .node "SPLIT" clause extras substeps =>
      (decodeSplitExtras extras).any (fun options =>
        let result := Split.Level7Adapter.construction options clause
        result.progress && substeps.roots == result.goals) && Forest.transitionOk ctx worlds index substeps
    | .urewrite clause extras substeps =>
      (match substeps.roots with
      | [result] => result != clause &&
          Rewrite.Unconditional.rowOk ctx worlds ⟨extras.theoryName, index⟩ extras.mode clause result
      | _ => false) && Forest.transitionOk ctx worlds index substeps
    | .crewrite plan substeps =>
      ((Plan.live plan).sourceOk (Level9.Mixed.worldContext ctx worlds index) worlds index &&
        plan.fields.prime.reverse != plan.fields.original &&
        substeps.roots == Rewrite.Conditional.TacticPlan.children plan) &&
      Forest.transitionOk ctx worlds index substeps
    | .node _ _ _ _ => false
    | .short method _ _ => method == "STOP"

  def Forest.transitionOk (ctx : Context) (worlds : List World) (index : Nat) : Forest → Bool
    | .endAt _ => true
    | .cons head tail => head.transitionOk ctx worlds index && Forest.transitionOk ctx worlds index tail
end

/-- First-match world selection uses the fully checked supplied world list. -/
def recompute (ctx : Context) (worlds : List World) (extras : Extras) (old : Goals) :
    Option Forest := do
  let world ← World.resolve ctx extras.worldIndex worlds
  runForest (extras.control ctx worlds world) extras.strategy extras.maxDepth extras.strategy old

/-- TACTIC.WATERFALL-OKP on the supported producer. Proper typed old
clauses already represent the source LIST-LIST-FIX projection. -/
def sourceOk (ctx : Context) (worlds : List World) (method : String) (extras : Extras)
    (old current : Goals) : Bool :=
  method == "WATERFALL" && extras.records.shapeOk &&
    extras.records.roots == old && extras.records.frontier == current &&
    old != current && recompute ctx worlds extras old == some extras.records

def rawSourceOk (decodeTerm : Object → Option Term) (ctx : Context) (worlds : List World)
    (method : String) (raw : Object) (old current : Goals) : Bool :=
  (Extras.decode decodeTerm raw).any fun extras => sourceOk ctx worlds method extras old current

/-- The lower builder uses the actual residual appeal and the formulas
derived from the exact forced child slice. -/
def CrewriteRouting (ctx : Context) (worlds : List World) (index : Nat)
    (plan : Level10.Live.Plan) (input : GoalVector ctx (Rewrite.Conditional.TacticPlan.children plan))
    (parent : Level1.Appeal) : Prop :=
  let parts := input.split (Plan.live plan).view.prime.toList (Rewrite.forcedClauses plan.fields.forced)
  ∃ (forces : Rewrite.FormulaVector ctx plan.fields.forced) (goal : Formula),
    Rewrite.ForcedBridge.general.lowerVector plan.fields.forced parts.2 = some forces ∧
    clauseFormula plan.fields.original = some goal ∧
    Level10.Live.build (Level9.Mixed.worldContext ctx worlds index) worlds index plan goal
      (parts.1.proofs ++ forces.proofs) = some parent

mutual
  /-- Route the actual child appeals in source order. -/
  inductive StepRouting (ctx : Context) (worlds : List World) (index : Nat) (pool : List Level1.Appeal) :
      Waterstep → Level1.Appeal → Prop where
    | stop {tree : Waterstep} {claim : Formula} {proof : Level1.Appeal}
        (tag : tree.method = "STOP") (valid : tree.transitionOk ctx worlds index = true)
        (formula : clauseFormula tree.clause = some claim)
        (first : pool.find? (fun p => p.claim == claim) = some proof) :
        StepRouting ctx worlds index pool tree proof
    | split {clause : Clause} {extras : Object} {substeps : Forest}
        {options : Split.Options} {proof : Level1.Appeal} {children : List Level1.Appeal}
        (decoded : decodeSplitExtras extras = some options)
        (routed : ForestRouting ctx worlds index pool substeps children)
        (row : Split.Level7Adapter.RowWitness ctx options clause children proof) :
        StepRouting ctx worlds index pool (.node "SPLIT" clause extras substeps) proof

    | urewrite {clause result : Clause} {extras : UrewriteRecord} {substeps : Forest}
        {proof child : Level1.Appeal} (roots : substeps.roots = [result])
        (routed : ForestRouting ctx worlds index pool substeps [child])
        (row : Rewrite.Unconditional.RowWitness ctx worlds ⟨extras.theoryName, index⟩
          clause result child proof) :
        StepRouting ctx worlds index pool (.urewrite clause extras substeps) proof

    | crewrite {plan : Level10.Live.Plan} {substeps : Forest} {parent : Level1.Appeal}
        (input : GoalVector ctx (Rewrite.Conditional.TacticPlan.children plan))
        (roots : substeps.roots = Rewrite.Conditional.TacticPlan.children plan)
        (routed : ForestRouting ctx worlds index pool substeps input.proofs)
        (row : CrewriteRouting ctx worlds index plan input parent) :
        StepRouting ctx worlds index pool (.crewrite plan substeps) parent

  inductive ForestRouting (ctx : Context) (worlds : List World) (index : Nat) (pool : List Level1.Appeal) :
      Forest → List Level1.Appeal → Prop where
    | endAt (atom : Atom) : ForestRouting ctx worlds index pool (.endAt atom) []
    | cons {head : Waterstep} {tail : Forest} {proof : Level1.Appeal} {proofs : List Level1.Appeal}
        (first : StepRouting ctx worlds index pool head proof) (rest : ForestRouting ctx worlds index pool tail proofs) :
        ForestRouting ctx worlds index pool (.cons head tail) (proof :: proofs)
end

end Silmaril.Milawa.Level11.Waterfall
