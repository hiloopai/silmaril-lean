module
public import Silmaril.Formats.Lemon.Table.Construction.First.Thms
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Defs
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.First.Extended
meta import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Read

namespace Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.First

open Silmaril.Formats.Lemon.Table.Construction.First
open Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned
open Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.First

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000

private theorem entries :
    checkEntries extendedGrammar extendedWitness 0 extendedWitness.entries.size = true := by
  change checkEntries _ _ 0 134 = true
  refine checkEntries_append (left := 24) (right := 110) ?_ ?_
  · replay_source_equality
  refine checkEntries_append (left := 24) (right := 86) ?_ ?_
  · replay_source_equality
  refine checkEntries_append (left := 24) (right := 62) ?_ ?_
  · replay_source_equality
  refine checkEntries_append (left := 24) (right := 38) ?_ ?_
  · replay_source_equality
  refine checkEntries_append (left := 24) (right := 14) ?_ ?_
  · replay_source_equality
  replay_source_equality

private theorem rules :
    checkRules extendedGrammar extendedWitness 0 extendedGrammar.rules.size = true := by
  change checkRules _ _ 0 414 = true
  refine checkRules_append (left := 48) (right := 366) ?_ ?_
  · replay_source_equality
  refine checkRules_append (left := 48) (right := 318) ?_ ?_
  · replay_source_equality
  refine checkRules_append (left := 48) (right := 270) ?_ ?_
  · replay_source_equality
  refine checkRules_append (left := 48) (right := 222) ?_ ?_
  · replay_source_equality
  refine checkRules_append (left := 48) (right := 174) ?_ ?_
  · replay_source_equality
  refine checkRules_append (left := 48) (right := 126) ?_ ?_
  · replay_source_equality
  refine checkRules_append (left := 48) (right := 78) ?_ ?_
  · replay_source_equality
  refine checkRules_append (left := 48) (right := 30) ?_ ?_
  · replay_source_equality
  replay_source_equality

public theorem extended_first : Exact extendedGrammar extendedWitness :=
  exact_of_checks entries rules

end Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.First
