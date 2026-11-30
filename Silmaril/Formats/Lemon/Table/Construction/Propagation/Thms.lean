module
public import Silmaril.Formats.Lemon.Table.Construction.Propagation.Defs
import Silmaril.Proofs.Formats.Lemon.Construction.Propagation

namespace Silmaril.Formats.Lemon.Table.Construction.Propagation

/-- Coverage of all edges and seeds, plus a decreasing provenance chain for
each listed bit, characterizes the least propagated sets. -/
public theorem exact_of_checks {w : Witness} (checked : checkRows w 0 w.rowCount = true)
    (a : Address) (bit : Nat) : w.contains a bit = true ↔ Derives w a bit :=
  Proofs.Formats.Lemon.Construction.Propagation.exact_of_checks checked a bit

public theorem checkRows_append {w : Witness} {start left right : Nat}
    (first : checkRows w start left = true)
    (last : checkRows w (start + left) right = true) :
    checkRows w start (left + right) = true :=
  Proofs.Formats.Lemon.Construction.Propagation.checkRows_append first last

end Silmaril.Formats.Lemon.Table.Construction.Propagation
