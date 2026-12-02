module

public import Silmaril.Logic.Milawa.ClauseRewrite.Live.Record.Defs

public section

namespace Silmaril.Milawa.ClauseRewrite.Live.Proofs

open Level8 (Trace CcStep)

mutual
  theorem eqtrace_decode (tree : Level8.EqTrace.Tree) : (EqTraceRecord.ofTree tree).toTree = tree := by
    cases tree with
    | node method ends children => simp [EqTraceRecord.ofTree, EqTraceRecord.toTree, eqtraces_decode children]
  termination_by sizeOf tree

  theorem eqtraces_decode (trees : List Level8.EqTrace.Tree) :
      (EqTraceRecords.ofTrees trees).toTrees = trees := by
    cases trees with
    | nil => rfl
    | cons head rest =>
      simp [EqTraceRecords.ofTrees, EqTraceRecords.toTrees, eqtrace_decode head, eqtraces_decode rest]
  termination_by sizeOf trees
end

mutual
  theorem trace_decode_encode (trace : Trace) : (TraceRecord.encode trace).toTrace = trace := by
    cases trace with
    | leaf | negativeIf | ground | unconditionalRule => rfl
    | transitivity _ first second =>
      simp [TraceRecord.encode, TraceRecord.toTrace, trace_decode_encode first, trace_decode_encode second]
    | weakening _ child | not _ child _ =>
      simp [TraceRecord.encode, TraceRecord.toTrace, trace_decode_encode child]
    | specialIf _ _ condition selected =>
      simp [TraceRecord.encode, TraceRecord.toTrace, trace_decode_encode condition, trace_decode_encode selected]
    | unconditionalIfSame _ _ yes no =>
      simp [TraceRecord.encode, TraceRecord.toTrace, trace_decode_encode yes, trace_decode_encode no]
    | rewriteIf _ _ test yes no =>
      simp [TraceRecord.encode, TraceRecord.toTrace, trace_decode_encode test, trace_decode_encode yes,
        trace_decode_encode no]
    | assumptions _ extras => simp [TraceRecord.encode, TraceRecord.toTrace, eqtrace_decode extras]
    | conditionalRule _ children | congruence _ _ children =>
      simp [TraceRecord.encode, TraceRecord.toTrace, traces_decode_encode children]
  termination_by sizeOf trace

  theorem traces_decode_encode (traces : List Trace) : (TraceRecords.encode traces).toList = traces := by
    cases traces with
    | nil => rfl
    | cons head rest =>
      simp [TraceRecords.encode, TraceRecords.toList, trace_decode_encode head, traces_decode_encode rest]
  termination_by sizeOf traces
end

theorem trace_decode {trace : Trace} {record : TraceRecord}
    (encoded : TraceRecord.ofTrace trace = some record) : record.toTrace = trace := by
  cases encoded
  exact trace_decode_encode trace

theorem step_decode {step : CcStep} {record : StepRecord}
    (encoded : StepRecord.ofStep step = some record) : record.toStep = step := by
  cases step with
  | mk term box evidence =>
    cases evidence with
    | contradiction trace =>
      cases encoded
      simp [StepRecord.toStep, eqtrace_decode]
    | rewrite trace =>
      cases encoded
      simp [StepRecord.toStep, trace_decode_encode]

theorem steps_decode {steps : List CcStep} {records : List StepRecord}
    (encoded : steps.mapM StepRecord.ofStep = some records) : records.map StepRecord.toStep = steps := by
  induction steps generalizing records with
  | nil => cases encoded; rfl
  | cons head tail ih =>
    cases headEq : StepRecord.ofStep head <;> cases tailEq : tail.mapM StepRecord.ofStep <;>
      simp [List.mapM_cons, headEq, tailEq] at encoded
    subst records
    simp [step_decode headEq, ih tailEq]

end Silmaril.Milawa.ClauseRewrite.Live.Proofs
