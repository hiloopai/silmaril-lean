module

public import NativeQuery
public import Compared
public import Silmaril.Logic.Lem.Directives.Readback.Provenance.Maybe
public import Silmaril.Logic.Lem.Directives.Readback.Provenance.Observed
import all Silmaril.Logic.Lem.Shallow.Standard
import all Init.Data.String.Modify

/-! Compare the actual native declaration and assertion fields in isolation. -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Paired
open Directives.Readback.Provenance NativeFields
set_option maxRecDepth 500000
set_option maxHeartbeats 4000000

abbrev query := Maybe.profile target
abbrev optionKeys := options.map (claimKey query.owner)

theorem declarationRows : query.valid probes := by decide +kernel

theorem labels : keys.filter (fun k => decide (k.dropLast = query.owner)) = optionKeys ∧
    optionKeys.Nodup ∧ options.length = 23 ∧ ∀ xs ∈ options, xs[2]? = some query.theory := by decide +kernel

theorem entireTable : query.total (Options.table (target == .isabelle)) := by decide +kernel

def imported := options.flatMap (occurrences (Options.table (target == .isabelle)))

theorem coverageRows : query.seen imported ∧ imported.length = (if target == .hol then 94 else 100) := by
  decide +kernel

-- Shadow *one* of the two occurrences of Nothing in the actual
-- first proposition, preserving the basename and instantiated type.
def shadow := (options.headD []).set 18 "Other"

theorem rejectShadow :
    (options.headD [])[17]? = some "const" ∧
    (read (Options.table (target == .isabelle)) (shadow.take 4) .bool shadow).isNone := by decide +kernel

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Paired
