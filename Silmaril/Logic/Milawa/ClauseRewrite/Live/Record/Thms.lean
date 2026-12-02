module

public import Silmaril.Logic.Milawa.ClauseRewrite.Live.Record.Defs
import Silmaril.Proofs.Logic.Milawa.ClauseRewrite.Live.Record

public section

namespace Silmaril.Milawa.ClauseRewrite.Live

theorem EqTraceRecord.decode_ofTree (tree : Level8.EqTrace.Tree) : (ofTree tree).toTree = tree :=
  Proofs.eqtrace_decode tree

theorem TraceRecord.decode_encode (trace : Level8.Trace) : (encode trace).toTrace = trace :=
  Proofs.trace_decode_encode trace

/-- The successful slow projection retains every supported constructor and
child position, including complete rule and substitution fields. -/
theorem TraceRecord.decode_ofTrace {trace : Level8.Trace} {record : TraceRecord}
    (encoded : ofTrace trace = some record) : record.toTrace = trace :=
  Proofs.trace_decode encoded

theorem StepRecord.decode_steps {steps : List Level8.CcStep} {records : List StepRecord}
    (encoded : steps.mapM ofStep = some records) : records.map toStep = steps :=
  Proofs.steps_decode encoded

end Silmaril.Milawa.ClauseRewrite.Live
