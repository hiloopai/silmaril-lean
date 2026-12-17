module

import Silmaril.Semantics.SQLite.Relational.Compiler.Thms
import Silmaril.Semantics.SQLite.Relational.Compiler.Profile.Thms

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

-- High-level profiles
#check @Profile.HighLevelImpl.denote
#check @Profile.HighLevelImpl.parseGraph
#check @Profile.HighLevelImpl.SyntacticExtends
#check @Profile.HighLevelImpl.SemanticsExtendsOnAccepted
#check @Profile.HighLevelImpl.parseGraph_refines_of_syntacticExtends
#check @Profile.HighLevelImpl.denote_refines_of_extends
#check @Profile.HighLevelImpl.agreesOnCommon_of_sameSemantics

end Silmaril.SQLite.Relational.Compiler.Checks
