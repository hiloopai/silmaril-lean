module

public import Silmaril.Formats.Sqlite.File.RowUpdate.Defs
import Silmaril.Proofs.Formats.Sqlite.File.RowUpdate.Effect

public section
namespace Silmaril.Formats.Sqlite.File.RowUpdate

/-- Success requires the complete immutable preimage and preserves the length
and each byte outside the union of the planned page spans. -/
theorem Plan.apply?_effect {plan : Plan} {current out : Bytes}
    (h : plan.apply? current = some out) :
    current = plan.image.source ∧ out.length = current.length ∧ ∀ i : Nat,
      (∀ p ∈ plan.edits, ¬ (p.start plan.image.header.pageSize ≤ i ∧
        i < p.start plan.image.header.pageSize + p.expected.length)) →
      out.data[i]? = current.data[i]? :=
  Silmaril.Proofs.Formats.Sqlite.File.RowUpdate.apply?_effect h

end Silmaril.Formats.Sqlite.File.RowUpdate
