module

public import Silmaril.Logic.Milawa.ClauseRewrite.Live.Record.Defs

public section

namespace Silmaril.Milawa.ClauseRewrite.Live.Proofs

open Level8 (Trace CcStep)

mutual
  theorem trace_decode {trace : Trace} {record : TraceRecord}
      (encoded : TraceRecord.ofTrace trace = some record) : record.toTrace = trace := by
    cases trace with
    | leaf | ground | unconditionalRule =>
      cases encoded
      rfl
    | transitivity header first second =>
      cases left : TraceRecord.ofTrace first <;> cases right : TraceRecord.ofTrace second <;>
        simp [TraceRecord.ofTrace, left, right] at encoded
      subst record
      simp [TraceRecord.toTrace, trace_decode left, trace_decode right]
    | weakening header child =>
      cases childEq : TraceRecord.ofTrace child <;> simp [TraceRecord.ofTrace, childEq] at encoded
      subst record
      simp [TraceRecord.toTrace, trace_decode childEq]
    | conditionalRule app children =>
      cases listEq : TraceRecords.ofList children <;> simp [TraceRecord.ofTrace, listEq] at encoded
      subst record
      simp [TraceRecord.toTrace, traces_decode listEq]
    | congruence header kind children =>
      cases listEq : TraceRecords.ofList children <;> simp [TraceRecord.ofTrace, listEq] at encoded
      subst record
      simp [TraceRecord.toTrace, traces_decode listEq]
    | _ => simp [TraceRecord.ofTrace] at encoded
  termination_by sizeOf trace

  theorem traces_decode {traces : List Trace} {records : TraceRecords}
      (encoded : TraceRecords.ofList traces = some records) : records.toList = traces := by
    cases traces with
    | nil => cases encoded; rfl
    | cons head tail =>
      cases headEq : TraceRecord.ofTrace head <;> cases tailEq : TraceRecords.ofList tail <;>
        simp [TraceRecords.ofList, headEq, tailEq] at encoded
      subst records
      simp [TraceRecords.toList, trace_decode headEq, traces_decode tailEq]
  termination_by sizeOf traces
end

theorem step_decode {step : CcStep} {record : StepRecord}
    (encoded : StepRecord.ofStep step = some record) : record.toStep = step := by
  cases step with
  | mk term box evidence =>
    cases evidence with
    | contradiction trace =>
      cases trace with
      | node method ends children =>
        cases children with
        | nil => cases encoded; rfl
        | cons _ _ => simp [StepRecord.ofStep] at encoded
    | rewrite trace =>
      cases traceEq : TraceRecord.ofTrace trace <;> simp [StepRecord.ofStep, traceEq] at encoded
      subst record
      simp [StepRecord.toStep, trace_decode traceEq]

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
