module
public import Silmaril.Formats.Lemon.Table.Construction.Actions.Thms
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Actions.Extended
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Construction.Extended
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Lookahead.Extended
meta import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Read

namespace Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Actions

open Silmaril.Formats.Lemon.Table.Construction.Actions
open Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned (extendedGrammar)
open Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Construction (extendedWitness)
open Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Lookahead.Extended (graph)
open Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Actions.Extended (witness)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

private theorem header : checkHeader extendedGrammar extendedWitness witness = true := by
  replay_source_equality

private theorem rows :
    checkRows extendedGrammar extendedWitness graph witness 0 extendedWitness.rowCount = true := by
  change checkRows _ _ _ _ 0 879 = true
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

public theorem extended_actions : Exact extendedGrammar extendedWitness graph witness :=
  exact_of_checks header rows

end Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Actions
