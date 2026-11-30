module
public import Silmaril.Formats.Lemon.Table.Construction.Lookahead.Thms
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Defs
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Construction.Extended
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.First.Extended
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Lookahead.Extended
meta import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Read

namespace Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Lookahead

open Silmaril.Formats.Lemon.Table.Construction
open Silmaril.Formats.Lemon.Table.Construction.Lookahead
open Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned (extendedGrammar)
open Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Lookahead.Extended (graph cache)

private abbrev lr := Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Construction.extendedWitness
private abbrev first := Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.First.extendedWitness

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000

private theorem items : checkItems extendedGrammar lr first cache 0 lr.rowCount = true := by
  change checkItems extendedGrammar lr first cache 0 879 = true
  refine checkItems_append (left := 64) (right := 815) ?_ ?_
  · replay_source_equality
  refine checkItems_append (left := 64) (right := 751) ?_ ?_
  · replay_source_equality
  refine checkItems_append (left := 64) (right := 687) ?_ ?_
  · replay_source_equality
  refine checkItems_append (left := 64) (right := 623) ?_ ?_
  · replay_source_equality
  refine checkItems_append (left := 64) (right := 559) ?_ ?_
  · replay_source_equality
  refine checkItems_append (left := 64) (right := 495) ?_ ?_
  · replay_source_equality
  refine checkItems_append (left := 64) (right := 431) ?_ ?_
  · replay_source_equality
  refine checkItems_append (left := 64) (right := 367) ?_ ?_
  · replay_source_equality
  refine checkItems_append (left := 64) (right := 303) ?_ ?_
  · replay_source_equality
  refine checkItems_append (left := 64) (right := 239) ?_ ?_
  · replay_source_equality
  refine checkItems_append (left := 64) (right := 175) ?_ ?_
  · replay_source_equality
  refine checkItems_append (left := 64) (right := 111) ?_ ?_
  · replay_source_equality
  refine checkItems_append (left := 64) (right := 47) ?_ ?_
  · replay_source_equality
  replay_source_equality

private theorem suffixes : checkSuffixes extendedGrammar first cache 0 extendedGrammar.rules.size = true := by
  change checkSuffixes extendedGrammar first cache 0 414 = true
  refine checkSuffixes_append (left := 32) (right := 382) ?_ ?_
  · replay_source_equality
  refine checkSuffixes_append (left := 32) (right := 350) ?_ ?_
  · replay_source_equality
  refine checkSuffixes_append (left := 32) (right := 318) ?_ ?_
  · replay_source_equality
  refine checkSuffixes_append (left := 32) (right := 286) ?_ ?_
  · replay_source_equality
  refine checkSuffixes_append (left := 32) (right := 254) ?_ ?_
  · replay_source_equality
  refine checkSuffixes_append (left := 32) (right := 222) ?_ ?_
  · replay_source_equality
  refine checkSuffixes_append (left := 32) (right := 190) ?_ ?_
  · replay_source_equality
  refine checkSuffixes_append (left := 32) (right := 158) ?_ ?_
  · replay_source_equality
  refine checkSuffixes_append (left := 32) (right := 126) ?_ ?_
  · replay_source_equality
  refine checkSuffixes_append (left := 32) (right := 94) ?_ ?_
  · replay_source_equality
  refine checkSuffixes_append (left := 32) (right := 62) ?_ ?_
  · replay_source_equality
  refine checkSuffixes_append (left := 32) (right := 30) ?_ ?_
  · replay_source_equality
  replay_source_equality

private theorem links : checkLinks lr (cache.tables lr.rowCount extendedGrammar.rules.size) graph 0 graph.rowCount = true := by
  change checkLinks lr (cache.tables lr.rowCount extendedGrammar.rules.size) graph 0 879 = true
  refine checkLinks_append (left := 24) (right := 855) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 831) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 807) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 783) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 759) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 735) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 711) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 687) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 663) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 639) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 615) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 591) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 567) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 543) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 519) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 495) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 471) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 447) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 423) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 399) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 375) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 351) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 327) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 303) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 279) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 255) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 231) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 207) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 183) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 159) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 135) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 111) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 87) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 63) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 39) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 15) ?_ ?_
  · replay_source_equality
  replay_source_equality

private theorem propagation : Propagation.checkRows graph 0 graph.rowCount = true := by
  change Propagation.checkRows graph 0 879 = true
  refine Propagation.checkRows_append (left := 24) (right := 855) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 831) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 807) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 783) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 759) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 735) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 711) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 687) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 663) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 639) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 615) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 591) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 567) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 543) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 519) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 495) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 471) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 447) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 423) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 399) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 375) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 351) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 327) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 303) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 279) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 255) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 231) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 207) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 183) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 159) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 135) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 111) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 87) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 63) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 39) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 15) ?_ ?_
  · replay_source_equality
  replay_source_equality

public theorem extended_lookahead (a : Propagation.Address) (bit : Nat) :
    graph.contains a bit = true ↔ Derives extendedGrammar
      Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Construction.extendedWitness
      Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.First.extendedWitness a bit :=
  Lookahead.exact_of_checks rfl items suffixes links propagation a bit

end Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Lookahead
