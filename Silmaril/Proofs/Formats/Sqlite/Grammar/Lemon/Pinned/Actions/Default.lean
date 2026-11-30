module
public import Silmaril.Formats.Lemon.Table.Construction.Actions.Thms
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Actions.Default
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Construction.Default
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Lookahead.Default
meta import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Read

namespace Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Actions

open Silmaril.Formats.Lemon.Table.Construction.Actions
open Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned (defaultGrammar)
open Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Construction (defaultWitness)
open Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Lookahead.Default (graph)
open Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Actions.Default (witness)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

private theorem header : checkHeader defaultGrammar defaultWitness witness = true := by
  replay_source_equality

private theorem rows :
    checkRows defaultGrammar defaultWitness graph witness 0 defaultWitness.rowCount = true := by
  change checkRows _ _ _ _ 0 867 = true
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

public theorem default_actions : Exact defaultGrammar defaultWitness graph witness :=
  exact_of_checks header rows

end Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Actions
