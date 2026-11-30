module
public import Silmaril.Formats.Lemon.Table.Construction.First.Thms
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Defs
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.First.Default
meta import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Read

namespace Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.First

open Silmaril.Formats.Lemon.Table.Construction.First
open Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned
open Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.First

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000

private theorem entries :
    checkEntries defaultGrammar defaultWitness 0 defaultWitness.entries.size = true := by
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
    checkRules defaultGrammar defaultWitness 0 defaultGrammar.rules.size = true := by
  change checkRules _ _ 0 412 = true
  refine checkRules_append (left := 48) (right := 364) ?_ ?_
  · replay_source_equality
  refine checkRules_append (left := 48) (right := 316) ?_ ?_
  · replay_source_equality
  refine checkRules_append (left := 48) (right := 268) ?_ ?_
  · replay_source_equality
  refine checkRules_append (left := 48) (right := 220) ?_ ?_
  · replay_source_equality
  refine checkRules_append (left := 48) (right := 172) ?_ ?_
  · replay_source_equality
  refine checkRules_append (left := 48) (right := 124) ?_ ?_
  · replay_source_equality
  refine checkRules_append (left := 48) (right := 76) ?_ ?_
  · replay_source_equality
  refine checkRules_append (left := 48) (right := 28) ?_ ?_
  · replay_source_equality
  replay_source_equality

public theorem default_first : Exact defaultGrammar defaultWitness :=
  exact_of_checks entries rules

end Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.First
