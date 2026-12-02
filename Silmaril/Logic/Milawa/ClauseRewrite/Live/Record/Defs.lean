module

public import Silmaril.Logic.Milawa.Level8.Defs

@[expose] public section

namespace Silmaril.Milawa.ClauseRewrite.Live

open Level8 (Trace TraceHeader LeafMethod CcStep)

mutual
  inductive EqTraceRecord where
    | node (method : Level8.EqTrace.Method) (ends : Level8.EqTrace.Endpoints)
        (children : EqTraceRecords)
    deriving DecidableEq, Repr

  inductive EqTraceRecords where
    | nil
    | cons (head : EqTraceRecord) (rest : EqTraceRecords)
    deriving DecidableEq, Repr
end

mutual
  def EqTraceRecord.ofTree : Level8.EqTrace.Tree → EqTraceRecord
    | .node method ends children => .node method ends (EqTraceRecords.ofTrees children)

  def EqTraceRecords.ofTrees : List Level8.EqTrace.Tree → EqTraceRecords
    | [] => .nil
    | head :: rest => .cons (EqTraceRecord.ofTree head) (EqTraceRecords.ofTrees rest)
end

mutual
  def EqTraceRecord.toTree : EqTraceRecord → Level8.EqTrace.Tree
    | .node method ends children => .node method ends children.toTrees

  def EqTraceRecords.toTrees : EqTraceRecords → List Level8.EqTrace.Tree
    | .nil => []
    | .cons head rest => head.toTree :: rest.toTrees
end

mutual
  /-- Exact record fields for traces emitted by the live recurrence. -/
  inductive TraceRecord where
    | leaf (header : TraceHeader) (method : LeafMethod)
    | trans (header : TraceHeader) (first second : TraceRecord)
    | weakening (header : TraceHeader) (child : TraceRecord)
    | assumptions (header : TraceHeader) (extras : EqTraceRecord)
    | ground (header : TraceHeader) (depth : Nat)
    | unconditionalRule (header : TraceHeader) (rule : Rule) (sigma : Substitution)
    | conditionalRule (header : TraceHeader) (rule : Rule) (sigma : Substitution) (children : TraceRecords)
    | congruence (header : TraceHeader) (kind : Level8.Congruence.Kind) (children : TraceRecords)
    deriving DecidableEq, Repr

  inductive TraceRecords where
    | nil
    | cons (head : TraceRecord) (tail : TraceRecords)
    deriving DecidableEq, Repr
end

mutual
  def TraceRecord.ofTrace : Trace → Option TraceRecord
    | .leaf header method => some (.leaf header method)
    | .transitivity header first second => do
      return .trans header (← TraceRecord.ofTrace first) (← TraceRecord.ofTrace second)
    | .weakening header child => do
      return .weakening header (← TraceRecord.ofTrace child)
    | .assumptions header extras => some (.assumptions header (EqTraceRecord.ofTree extras))
    | .ground header depth => some (.ground header depth)
    | .unconditionalRule app => some (.unconditionalRule app.target app.rule app.sigma)
    | .conditionalRule app children => do
      return .conditionalRule app.target app.rule app.sigma (← TraceRecords.ofList children)
    | .congruence header kind children => do
      return .congruence header kind (← TraceRecords.ofList children)
    | _ => none

  def TraceRecords.ofList : List Trace → Option TraceRecords
    | [] => some .nil
    | first :: rest => do
      return .cons (← TraceRecord.ofTrace first) (← TraceRecords.ofList rest)
end

mutual
  def TraceRecord.toTrace : TraceRecord → Trace
    | .leaf header method => .leaf header method
    | .trans header first second => .transitivity header first.toTrace second.toTrace
    | .weakening header child => .weakening header child.toTrace
    | .assumptions header extras => .assumptions header extras.toTree
    | .ground header depth => .ground header depth
    | .unconditionalRule header rule sigma => .unconditionalRule ⟨header, rule, sigma⟩
    | .conditionalRule header rule sigma children => .conditionalRule ⟨header, rule, sigma⟩ children.toList
    | .congruence header kind children => .congruence header kind children.toList

  def TraceRecords.toList : TraceRecords → List Trace
    | .nil => []
    | .cons head tail => head.toTrace :: tail.toList
end

inductive StepRecordEvidence where
  | rewrite (trace : TraceRecord)
  | contradiction (trace : EqTraceRecord)
  deriving DecidableEq, Repr

structure StepRecord where
  term : Term
  box : Level8.Hypbox
  evidence : StepRecordEvidence
  deriving DecidableEq, Repr

def StepRecord.ofStep (step : CcStep) : Option StepRecord := do
  match step.evidence with
  | .rewrite trace => return ⟨step.term, step.box, .rewrite (← TraceRecord.ofTrace trace)⟩
  | .contradiction trace => return ⟨step.term, step.box, .contradiction (EqTraceRecord.ofTree trace)⟩

def StepRecord.toStep (step : StepRecord) : CcStep :=
  ⟨step.term, step.box, match step.evidence with
    | .rewrite trace => .rewrite trace.toTrace
    | .contradiction trace => .contradiction trace.toTree⟩

end Silmaril.Milawa.ClauseRewrite.Live
