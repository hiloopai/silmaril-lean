module
import Silmaril.Formats.Lemon.Table.Construction.Witness.Thms
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Defs
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Construction.Default
meta import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Read

namespace Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Construction

open Silmaril.Formats.Lemon.Table.Construction
open Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned
open Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Construction

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000

private theorem groups : checkGroups defaultGrammar defaultWitness 0 defaultWitness.groups.size = true := by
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

private theorem rows : checkRows defaultGrammar defaultWitness 0 defaultWitness.rowCount = true := by
  change checkRows _ _ 0 867 = true
  refine checkRows_append (left := 32) (right := 835) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 803) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 771) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 739) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 707) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 675) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 643) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 611) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 579) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 547) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 515) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 483) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 451) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 419) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 387) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 355) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 323) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 291) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 259) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 227) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 195) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 163) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 131) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 99) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 67) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 35) ?_ ?_
  · replay_source_equality
  refine checkRows_append (left := 32) (right := 3) ?_ ?_
  · replay_source_equality
  replay_source_equality

public theorem default_lr0 : Exact defaultGrammar defaultWitness :=
  exact_of_checks (by rfl) groups rows

end Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Construction
