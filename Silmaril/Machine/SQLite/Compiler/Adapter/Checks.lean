module

import Silmaril.Machine.SQLite.Compiler.Adapter.Thms

/-! Consumer checks for the concrete shell-pipeline adapter. -/

namespace Silmaril.Machine.SQLite.Compiler.Adapter.Checks

-- Concrete adapter instances
#check shellParser
#check shellCompiler
#check shellInterpreter
#check shellSpec
#check shellNarrowParser
#check scanOnlyParser

-- Pipeline decomposition
#check shellPipeline_parse_error
#check shellPipeline_parse_ok_interp_ok
#check shellPipeline_parse_ok_interp_error

-- Compiler totality
#check shellCompiler_total

-- Coverage (conditional on parse)
#check shellPipeline_coverage_of

-- Narrow parser refinement
#check scanOnlyParser_wider_excludes

end Silmaril.Machine.SQLite.Compiler.Adapter.Checks
