module
public import Silmaril.Formats.Lemon.Table.Construction.First.Defs
import Silmaril.Proofs.Formats.Lemon.Construction.First

namespace Silmaril.Formats.Lemon.Table.Construction.First

/-- Every stored fact is grounded in a source rule and lower-ranked premises.
Every rule is checked for closure under nullable and FIRST propagation. -/
public theorem exact_of_checks {g : Grammar} {w : Witness}
    (entries : checkEntries g w 0 w.entries.size = true)
    (rules : checkRules g w 0 g.rules.size = true) : Exact g w :=
  Proofs.Formats.Lemon.Construction.First.exact_of_checks entries rules

public theorem nullableSuffix_exact {g : Grammar} {w : Witness} (exact : Exact g w)
    (rhs : List Slot) : nullableSuffix w rhs = true ↔ NullableSuffix g rhs :=
  Proofs.Formats.Lemon.Construction.First.nullableSuffix_exact exact rhs

public theorem firstSuffix_exact {g : Grammar} {w : Witness} (exact : Exact g w)
    (rhs : List Slot) (token : String) : firstSuffix w rhs token = true ↔ DerivesSuffix g rhs token :=
  Proofs.Formats.Lemon.Construction.First.firstSuffix_exact exact rhs token

public theorem checkEntries_append {g : Grammar} {w : Witness} {start left right : Nat}
    (first : checkEntries g w start left = true)
    (last : checkEntries g w (start + left) right = true) :
    checkEntries g w start (left + right) = true :=
  Proofs.Formats.Lemon.Construction.First.checkEntries_append first last

public theorem checkRules_append {g : Grammar} {w : Witness} {start left right : Nat}
    (first : checkRules g w start left = true)
    (last : checkRules g w (start + left) right = true) :
    checkRules g w start (left + right) = true :=
  Proofs.Formats.Lemon.Construction.First.checkRules_append first last

end Silmaril.Formats.Lemon.Table.Construction.First
