module
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted.Defs
import Silmaril.Formats.Lemon.Table.Runtime.Emitted.Thms
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Emitted.Default
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Emitted.Extended

namespace Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted

open Silmaril.Formats.Lemon.Table (Key RuleId)
open Silmaril.Formats.Lemon.Table.Runtime (PushControl)
open Silmaril.Formats.Lemon.Table.Runtime.Emitted (productionShapes runPushes)
open Silmaril.Formats.Lemon.Runtime (Hooks Input Parser)

/-- Every emitted rule's occurrence, LHS and signed RHS count agrees with
the corresponding production in the pinned active grammar. -/
public theorem Profile.ruleShapes_eq (profile : Profile) :
    profile.source.ruleShapes = productionShapes profile.grammar.rules := by
  cases profile
  · exact Default.ruleShapes
  · exact Extended.ruleShapes

/-- Every retained C row, including its default and all tagged terminal and
goto cells, decodes to the corresponding row in the normalized snapshot. -/
public theorem Profile.rows_eq (profile : Profile) :
    profile.source.rows.mapM (·.mapM profile.source.decodeRow) =
      some profile.normalized.rows := by
  cases profile
  · exact Default.rows_eq
  · exact Extended.rows_eq

/-- The source projection and normalized snapshot give the same push table
with fallback pairs ordered by name. This includes all row defaults and misses. -/
public theorem Profile.pushTable_eq (profile : Profile) :
    profile.source.pushTable profile.normalized.logicalStateCount profile.grammar =
      some (profile.normalized.pushTable profile.grammar) := by
  cases profile
  · exact Default.table_eq
  · exact Extended.table_eq

private theorem fallback_unique (profile : Profile) :
    (profile.normalized.fallback.map Prod.fst).Nodup := by
  cases profile
  · exact Default.fallbackUnique
  · exact Extended.fallbackUnique

/-- The source table induces the same decisions and push operations as the
normalized snapshot with its original fallback order. -/
public theorem Profile.machine_eq {T V : Type} (profile : Profile) (shiftValue : T → V) :
    (profile.source.pushTable profile.normalized.logicalStateCount profile.grammar).map
      (fun table => table.machine shiftValue) =
    some ((profile.normalized.tables.forPush profile.grammar).machine shiftValue) := by
  rw [profile.pushTable_eq, Option.map_some,
    profile.normalized.pushTable_machine (fallback_unique profile) profile.grammar shiftValue]

/-- Every finite sequence of push calls gives equal reports under the same
hooks. The requests include each call's fuel, original input and extra argument. -/
public theorem Profile.runPushes_eq {C A T V W O : Type} (profile : Profile)
    (shiftValue : T → V) (hooks : Hooks C A PushControl Key RuleId T V W O)
    (capacity : Nat) (requests : List (Nat × Input Key T × A))
    (parser : Parser C A PushControl Key V) (world : W) :
    (profile.source.pushTable profile.normalized.logicalStateCount profile.grammar).map
      (fun table => runPushes (table.machine shiftValue) hooks capacity requests parser world) =
      some (runPushes ((profile.normalized.tables.forPush profile.grammar).machine shiftValue)
        hooks capacity requests parser world) := by
  simpa only [Option.map_map, Option.map_some, Function.comp_def] using
    congrArg (Option.map (fun machine => runPushes machine hooks capacity requests parser world))
      (profile.machine_eq shiftValue)

end Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted
