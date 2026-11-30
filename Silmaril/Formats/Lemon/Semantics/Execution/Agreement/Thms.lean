module
public import Silmaril.Formats.Lemon.Semantics.Execution.Agreement.Defs
import Silmaril.Proofs.Formats.Lemon.RuntimeAgreement

namespace Silmaril.Formats.Lemon.Semantics

open Table.Runtime (PushTable PushControl)

/-- The finite check supplies agreement for every control and lookahead. -/
public theorem Agreement.of_check {table : PushTable} {policy : Policy PushControl}
    (checked : Agreement.check table policy = true) : Agreement table policy :=
  Proofs.Formats.Lemon.agreement_of_check checked

end Silmaril.Formats.Lemon.Semantics
