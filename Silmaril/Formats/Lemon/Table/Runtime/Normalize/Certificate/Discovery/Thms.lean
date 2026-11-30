module
public import Silmaril.Formats.Lemon.Table.Runtime.Normalize.Certificate.Discovery.Defs
import Silmaril.Proofs.Formats.Lemon.Normalization.Discovery

namespace Silmaril.Formats.Lemon.Table.Runtime.Normalization.Discovery

open Silmaril.Formats.Lemon.Table.Construction (Witness)

public theorem run_append (grammar : Grammar) (lr : Witness) (order original : StateOrder)
    (left right : Nat) (cursor : Cursor) :
    run grammar lr order original (left + right) cursor =
      (run grammar lr order original left cursor).bind (run grammar lr order original right) :=
  Proofs.Formats.Lemon.Normalization.Discovery.run_append grammar lr order original left right cursor

public theorem Exact.complete {grammar : Grammar} {lr : Witness} {order original : StateOrder}
    (checked : Exact grammar lr order original) :
    ∃ steps, run grammar lr order original steps (start lr) = some (finish lr) :=
  Proofs.Formats.Lemon.Normalization.Discovery.reach_run checked

end Silmaril.Formats.Lemon.Table.Runtime.Normalization.Discovery
