module

import Silmaril.Semantics.SQLite.Relational.Compiler.Thms

/-! Consumer checks for the Semantics-only compiler contracts module. -/

namespace Silmaril.SQLite.Relational.Compiler.Checks

-- Generic pipeline types
#check @pipelineFromAST
#check @pipeline
#check @pipelineFromASTRel
#check @pipelineRel

-- Refinement
#check @PipelineFromASTRefines
#check @PipelineRefines
#check @CompilationSoundAST
#check @CompilationSound
#check @AcceptedFormCoverageAST
#check @AcceptedFormCoverage

-- AST-level monotonicity
#check @pipelineFromAST_monotone
#check @pipelineFromASTRel_refines
#check @compilationSoundAST_of_refines

-- Text-level monotonicity
#check @pipeline_monotone
#check @pipelineRel_refines
#check @compilation_sound_of_pipeline_refines

-- Narrow parser
#check @NarrowParserRefines.refl
#check @NarrowParserRefines.trans
#check @NarrowParserWider.monotone_agree
#check @narrow_unspecified_not_error

end Silmaril.SQLite.Relational.Compiler.Checks
