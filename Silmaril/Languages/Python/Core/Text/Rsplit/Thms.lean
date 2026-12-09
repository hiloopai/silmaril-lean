module

public import Silmaril.Languages.Python.Core.Text.Rsplit.Defs
import Silmaril.Proofs.Languages.Python.Core.Text.Rsplit

public section
namespace Silmaril.Languages.Python.Core.Text.Rsplit

/-- The reversed partition search takes an eligible rightmost match, even
when candidate occurrences overlap. -/
theorem rightmost (source separator : Text) (offset : Nat)
    (found : ((List.range (source.points.length + 1 - separator.points.length)).reverse.find?
      (fun i => (source.points.drop i).take separator.points.length == separator.points)) = some offset) :
    (source.points.drop offset).take separator.points.length = separator.points ∧
    ∀ later, offset < later → later + separator.points.length ≤ source.points.length →
      (source.points.drop later).take separator.points.length ≠ separator.points :=
  Proofs.Languages.Python.Core.Text.Rsplit.rightmost source separator offset found

/-- Receiver-length fuel is sufficient for an unlimited split. -/
theorem collect_stable (separator : Text) (fuel extra : Nat) (source : Text) (suffix : List Text)
    (enough : source.points.length ≤ fuel) :
    collect separator (fuel + extra) source suffix = collect separator fuel source suffix :=
  Proofs.Languages.Python.Core.Text.Rsplit.collect_stable separator fuel extra source suffix enough

/-- At most one piece per split plus the unsplit prefix. -/
theorem collect_length (separator : Text) (fuel : Nat) (source : Text) (suffix : List Text) :
    (collect separator fuel source suffix).length ≤ fuel + suffix.length + 1 :=
  Proofs.Languages.Python.Core.Text.Rsplit.collect_length separator fuel source suffix

/-- The pieces reconstruct the original points in order, including empty
pieces and the unsplit prefix. -/
theorem collect_restore (separator : Text) (fuel : Nat) (source : Text) (suffix : List Text) :
    ∃ head tail, collect separator fuel source suffix = head :: tail ∧
      restore separator head.points tail = restore separator source.points suffix :=
  Proofs.Languages.Python.Core.Text.Rsplit.collect_restore separator fuel source suffix

end Silmaril.Languages.Python.Core.Text.Rsplit
