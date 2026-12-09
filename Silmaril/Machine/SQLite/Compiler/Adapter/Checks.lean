module

import Silmaril.Machine.SQLite.Compiler.Adapter.Thms
import Silmaril.Machine.SQLite.Compiler.Adapter.Profile.Thms

/-! Consumer checks for the concrete shell-pipeline adapter (read-only SELECT). -/

namespace Silmaril.Machine.SQLite.Compiler.Adapter.Checks

-- Concrete adapter instances
#check shellParser
#check shellCompiler
#check shellInterpreter
#check shellSpec
#check shellNarrowParser
#check scanOnlyParser

-- AST-level pipeline decomposition
#check shellPipelineFromAST_interp_ok
#check shellPipelineFromAST_interp_error

-- Compiler totality
#check shellCompiler_total

-- AST-level coverage
#check shellPipelineFromAST_coverage_of

-- Text-level pipeline decomposition
#check shellPipeline_parse_error
#check shellPipeline_parse_ok_interp_ok
#check shellPipeline_parse_ok_interp_error

-- Text-level coverage (conditional on parse)
#check shellPipeline_coverage_of

-- Narrow parser refinement
#check scanOnlyParser_wider_excludes

-- High-level SelectWhere bridge profiles
#check Profile.scanFilterParser
#check Profile.shellQuerySelect1?
#check Profile.selectWhereSuccess
#check Profile.scanProfile
#check Profile.scanFilterProfile
#check Profile.scanOnly_parseGraph_refines_scanFilter
#check Profile.scanOnly_denote_refines_scanFilter
#check Profile.scanOnly_agreesOnCommon_scanFilter
#check Profile.scanFilter_accepts_whereId2_of_parse
#check Profile.scanOnly_unsupported_whereId2_of_parse
#check Profile.whereId2_selectWhere_result
#check Profile.scanFilter_denote_whereId2_of_parse

end Silmaril.Machine.SQLite.Compiler.Adapter.Checks
