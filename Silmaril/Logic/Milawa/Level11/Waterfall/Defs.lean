module

public import Silmaril.Logic.Milawa.Level11.Split.Level7.Defs
public import Silmaril.Logic.Milawa.World.Defs

/-! Typed records and the supported strategy recurrence of TACTIC.WATERFALL. -/

@[expose] public section

namespace Silmaril.Milawa.Level11.Waterfall

/-- A cons spine's final atom is part of the record compared by WATERFALL. -/
inductive Atom where
  | symbol (name : String)
  | nat (value : Nat)
  deriving DecidableEq, Repr

mutual
  inductive Waterstep where
    | node (method : String) (clause : Clause) (extras : Object) (substeps : Forest)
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

def Waterstep.clause : Waterstep → Clause
  | .node _ clause _ _ | .short _ clause _ => clause

def Forest.roots : Forest → Goals
  | .endAt _ => []
  | .cons head tail => head.clause :: tail.roots

mutual
  def Waterstep.frontier : Waterstep → Goals
    | .node "STOP" clause _ _ | .short "STOP" clause _ => [clause]
    | .node _ _ _ substeps => substeps.frontier
    | .short _ _ _ => []

  def Forest.frontier : Forest → Goals
    | .endAt _ => []
    | .cons head tail => head.frontier ++ tail.frontier
end

mutual
  /-- RW.WATERSTEPP leaves extras uninterpreted and follows the substep cons spine. -/
  def Waterstep.shapeOk : Waterstep → Bool
    | .node _ clause _ substeps =>
      !clause.isEmpty && clause.all Term.syntaxOk && substeps.shapeOk
    | .short _ clause _ => !clause.isEmpty && clause.all Term.syntaxOk

  def Forest.shapeOk : Forest → Bool
    | .endAt _ => true
    | .cons head tail => head.shapeOk && tail.shapeOk
end

mutual
  /-- RW.WATERSTEP-ATBLP, separate from shape and strategy validation. -/
  def Waterstep.arityOk (ctx : Context) : Waterstep → Bool
    | .node _ clause _ substeps => clause.all (termAt ctx) && substeps.arityOk ctx
    | .short _ clause _ => clause.all (termAt ctx)

  def Forest.arityOk (ctx : Context) : Forest → Bool
    | .endAt _ => true
    | .cons head tail => head.arityOk ctx && tail.arityOk ctx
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
        | .cons extras children => return .node method clause extras (← decodeForest decodeTerm children)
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

inductive Technique where
  | rewrite
  | split (lift : Bool)
  | skip

def technique : Object → Technique
  | .symbol "UREWRITE" | .symbol "CREWRITE" | .symbol "CREWRITE-ONCE" => .rewrite
  | .symbol "SPLIT" => .split true
  | .symbol "NOLIFT-SPLIT" => .split false
  | _ => .skip

inductive Selection where
  | exhausted
  | unsupported
  | split (options : Split.Options) (goals : Goals)

/-- Scan the remaining strategy at one depth. A reached unsupported
rewrite is a gate, even when a later strategy entry could make progress. -/
def select (world : World) (clause : Clause) : Object → Selection
  | .cons action rest =>
    match technique action with
    | .rewrite => .unsupported
    | .split lift =>
      let options : Split.Options := ⟨lift, world.liftlimit, world.splitlimit⟩
      let split := Split.Level7Adapter.construction options clause
      if split.progress then .split options split.goals else select world clause rest
    | .skip => select world clause rest
  | _ => .exhausted

/-- Build the source forest in the input clause order. -/
def runList (onClause : Clause → Option Waterstep) : Goals → Option Forest
  | [] => some .nil
  | head :: tail => return .cons (← onClause head) (← runList onClause tail)

/-- At zero depth the source stops before scanning the strategy. A successful
split restarts the original strategy for each child at decreased depth. -/
def run (world : World) (strategy : Object) : Nat → Object → Clause → Option Waterstep
  | 0, _, clause => some (stop clause)
  | n + 1, steps, clause =>
    match select world clause steps with
    | .exhausted => some (stop clause)
    | .unsupported => none
    | .split options goals => do
      let children ← runList (run world strategy n strategy) goals
      return .node "SPLIT" clause (splitExtras options) children

def runForest (world : World) (strategy : Object) (depth : Nat) (steps : Object)
    (goals : Goals) : Option Forest :=
  runList (run world strategy depth steps) goals

mutual
  /-- The concrete recursive validation of emitted STOP and SPLIT rows. -/
  def Waterstep.transitionOk : Waterstep → Bool
    | .node "STOP" _ extras substeps => extras == .nil && substeps == Forest.nil
    | .node "SPLIT" clause extras substeps =>
      (decodeSplitExtras extras).any (fun options =>
        let result := Split.Level7Adapter.construction options clause
        result.progress && substeps.roots == result.goals) && substeps.transitionOk
    | .node _ _ _ _ => false
    | .short method _ _ => method == "STOP"

  def Forest.transitionOk : Forest → Bool
    | .endAt _ => true
    | .cons head tail => head.transitionOk && tail.transitionOk
end

/-- First-match world selection uses the fully checked supplied world list. -/
def recompute (ctx : Context) (worlds : List World) (extras : Extras) (old : Goals) :
    Option Forest := do
  let world ← World.resolve ctx extras.worldIndex worlds
  runForest world extras.strategy extras.maxDepth extras.strategy old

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

mutual
  /-- The routing records the actual STOP lookup and each SPLIT child's
  checked proof slice in source order. -/
  inductive StepRouting (ctx : Context) (pool : List Level1.Appeal) :
      Waterstep → Level1.Appeal → Prop where
    | stop {tree : Waterstep} {claim : Formula} {proof : Level1.Appeal}
        (tag : tree.method = "STOP") (valid : tree.transitionOk = true)
        (formula : clauseFormula tree.clause = some claim)
        (first : pool.find? (fun p => p.claim == claim) = some proof) :
        StepRouting ctx pool tree proof
    | split {clause : Clause} {extras : Object} {substeps : Forest}
        {options : Split.Options} {proof : Level1.Appeal} {children : List Level1.Appeal}
        (decoded : decodeSplitExtras extras = some options)
        (routed : ForestRouting ctx pool substeps children)
        (row : Split.Level7Adapter.RowWitness ctx options clause children proof) :
        StepRouting ctx pool (.node "SPLIT" clause extras substeps) proof

  inductive ForestRouting (ctx : Context) (pool : List Level1.Appeal) :
      Forest → List Level1.Appeal → Prop where
    | endAt (atom : Atom) : ForestRouting ctx pool (.endAt atom) []
    | cons {head : Waterstep} {tail : Forest} {proof : Level1.Appeal} {proofs : List Level1.Appeal}
        (first : StepRouting ctx pool head proof) (rest : ForestRouting ctx pool tail proofs) :
        ForestRouting ctx pool (.cons head tail) (proof :: proofs)
end

end Silmaril.Milawa.Level11.Waterfall
