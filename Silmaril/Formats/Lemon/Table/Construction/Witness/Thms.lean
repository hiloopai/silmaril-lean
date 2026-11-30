module
public import Silmaril.Formats.Lemon.Table.Construction.Witness.Defs
import Silmaril.Proofs.Formats.Lemon.Construction.Witness

namespace Silmaril.Formats.Lemon.Table.Construction

public theorem mem_starts {g : Grammar} {name : String} {i : Dotted} :
    i ∈ starts g name ↔ i.dot = 0 ∧ ∃ p, i.production g = some p ∧ p.lhs = name :=
  Proofs.Formats.Lemon.Construction.mem_starts

public theorem mem_advance {g : Grammar} {items : List Dotted} {slot : Slot} {j : Dotted} :
    j ∈ advance g items slot ↔ ∃ i ∈ items, i.next g = some slot ∧ j = i.advance :=
  Proofs.Formats.Lemon.Construction.mem_advance

/-- Full row coverage certifies the reachable LR(0) graph and its item closures. -/
public theorem exact_of_checks {g : Grammar} {w : Witness}
    (initial : checkInitial g w = true)
    (groups : checkGroups g w 0 w.groups.size = true)
    (rows : checkRows g w 0 w.rowCount = true) : Exact g w :=
  Proofs.Formats.Lemon.Construction.exact_of_checks initial groups rows

public theorem checkGroups_append {g : Grammar} {w : Witness} {start left right : Nat}
    (first : checkGroups g w start left = true)
    (last : checkGroups g w (start + left) right = true) :
    checkGroups g w start (left + right) = true :=
  Proofs.Formats.Lemon.Construction.checkGroups_append first last

public theorem checkRows_append {g : Grammar} {w : Witness} {start left right : Nat}
    (first : checkRows g w start left = true)
    (last : checkRows g w (start + left) right = true) :
    checkRows g w start (left + right) = true :=
  Proofs.Formats.Lemon.Construction.checkRows_append first last

end Silmaril.Formats.Lemon.Table.Construction
