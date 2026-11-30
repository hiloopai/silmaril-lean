module
import Silmaril.Formats.Lemon.Table.Construction.Witness.Thms
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Defs
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Construction.Extended
meta import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Read

namespace Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Construction

open Silmaril.Formats.Lemon.Table.Construction
open Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned
open Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Construction

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000

private theorem groups : checkGroups extendedGrammar extendedWitness 0 extendedWitness.groups.size = true := by
  change checkGroups _ _ 0 134 = true
  refine checkGroups_append (left := 16) (right := 118) ?_ ?_
  · replay_source_equality
  refine checkGroups_append (left := 16) (right := 102) ?_ ?_
  · replay_source_equality
  refine checkGroups_append (left := 16) (right := 86) ?_ ?_
  · replay_source_equality
  refine checkGroups_append (left := 16) (right := 70) ?_ ?_
  · replay_source_equality
  refine checkGroups_append (left := 16) (right := 54) ?_ ?_
  · replay_source_equality
  refine checkGroups_append (left := 16) (right := 38) ?_ ?_
  · replay_source_equality
  refine checkGroups_append (left := 16) (right := 22) ?_ ?_
  · replay_source_equality
  refine checkGroups_append (left := 16) (right := 6) ?_ ?_
  · replay_source_equality
  replay_source_equality

private theorem rows : checkRows extendedGrammar extendedWitness 0 extendedWitness.rowCount = true := by
  change checkRows _ _ 0 879 = true
  refine checkRows_append (left := 32) (right := 847) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 815) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 783) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 751) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 719) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 687) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 655) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 623) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 591) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 559) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 527) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 495) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 463) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 431) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 399) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 367) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 335) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 303) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 271) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 239) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 207) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 175) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 143) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 111) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 79) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 47) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 15) ?_ ?_
  · replay_source_equality
  replay_source_equality

public theorem extended_lr0 : Exact extendedGrammar extendedWitness :=
  exact_of_checks (by rfl) groups rows

end Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Construction
