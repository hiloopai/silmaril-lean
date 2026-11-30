module

import Silmaril.Compiler.C.Compact.Flow.Thms
import Silmaril.Compiler.C.Compact.Layout.Thms
import Silmaril.Compiler.C.Compact.Scalar.Thms
import Silmaril.Compiler.C.Compact.Template.Thms
import Silmaril.Compiler.C.Flow.Thms
import CompilesToExamples.CompactLayout.Checks

open Silmaril.Compiler.C

#print axioms Flow.Body.run_agrees
#print axioms Flow.Step.Agrees.comp
#print axioms Compact.Body.run_toFlow
#print axioms Compact.Layout.readMember_at
#print axioms Compact.Layout.onePast
#print axioms Compact.Layout.read_continuation
#print axioms Compact.Scalar.body_run_agrees
#print axioms Compact.Scalar.eval_toAil
#print axioms Compact.Template.Program.run_agrees
#print axioms Compact.Template.doubling_run
#print axioms CompilesToExamples.CompactLayout.memberProjection
#print axioms CompilesToExamples.CompactLayout.elaboratesMember
