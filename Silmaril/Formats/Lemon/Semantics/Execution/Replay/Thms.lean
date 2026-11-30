module
public import Silmaril.Formats.Lemon.Semantics.Execution.Replay.Defs
import Silmaril.Proofs.Formats.Lemon.NormalizedReplay.Policy
import Silmaril.Proofs.Formats.Lemon.NormalizedReplay.Agreement

namespace Silmaril.Formats.Lemon.Semantics.Replay

open Table (Grammar)

variable {input : Input} {grammar : Grammar} {chunks : Nat}

/-- Replay every checked row, bounded RHS window, folded goto and start edge
against the ordinary policy checker. -/
public theorem Input.policy_checked
    (covered : input.limit ≤ 128 * chunks) (checked : input.checkBlocks grammar chunks = true) :
    (input.policy grammar).check = true :=
  Proofs.Formats.Lemon.NormalizedReplay.policy_checked
    (Proofs.Formats.Lemon.NormalizedReplay.check_at_of_blocks covered checked)

/-- Sparse direct rows and the runtime query interface agree on the whole
alphabet and every control, including queries outside the stored domain. -/
public theorem Input.queries_agree
    (domain : input.checkDomain grammar = true)
    (covered : input.limit ≤ 128 * chunks) (checked : input.checkBlocks grammar chunks = true) :
    QueryAgreement (input.queries grammar) (input.policy grammar) :=
  Proofs.Formats.Lemon.NormalizedReplay.queries_agree domain
    (Proofs.Formats.Lemon.NormalizedReplay.check_at_of_blocks covered checked)

end Silmaril.Formats.Lemon.Semantics.Replay
