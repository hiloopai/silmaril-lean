module

public import Silmaril.Formats.Sqlite.Vacuum.InPlace.Defs
import Silmaril.Formats.Sqlite.Integrity.Integrated.Thms

public section
namespace Silmaril.Formats.Sqlite.Vacuum.InPlace

open Silmaril.Formats
open Integrity.Integrated (FullSpec check_pass_iff)

/-- Both byte strings meet the canonical full profile for the supplied
interpretation and the observed change is a checked rollback transition. -/
theorem Candidate.spec {interp : Integrity.Interpretation} {source : Bytes}
    (plan : Candidate interp source) :
    FullSpec interp source ∧ FullSpec interp plan.bytes ∧
      ∃ before after, decodeSupported source = .ok before ∧
        decodeSupported plan.bytes = .ok after ∧ Transition before after :=
  ⟨(check_pass_iff .full interp source).mp plan.checkedSource,
   (check_pass_iff .full interp plan.bytes).mp plan.checkedOutput, plan.transition⟩

end Silmaril.Formats.Sqlite.Vacuum.InPlace
