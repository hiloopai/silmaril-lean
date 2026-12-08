module

import Silmaril.Machine.SQLite.Compiler.Adapter.Thms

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

end Silmaril.Machine.SQLite.Compiler.Adapter.Checks
