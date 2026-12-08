module

import Silmaril.Semantics.SQLite.Relational.Compiler.Thms

/-! Consumer checks for the Semantics-only compiler contracts module. -/

namespace Silmaril.SQLite.Relational.Compiler.Checks

-- Generic pipeline types
#check @pipeline
#check @pipelineRel
#check @CompilationSound
#check @AcceptedFormCoverage

-- Monotonicity theorem
#check @pipeline_monotone
#check @pipelineRel_refines
#check @compilation_sound_of_pipeline_refines

-- Narrow parser
#check @NarrowParserRefines.refl
#check @NarrowParserRefines.trans
#check @NarrowParserWider.monotone_agree
#check @narrow_unspecified_not_error

end Silmaril.SQLite.Relational.Compiler.Checks
