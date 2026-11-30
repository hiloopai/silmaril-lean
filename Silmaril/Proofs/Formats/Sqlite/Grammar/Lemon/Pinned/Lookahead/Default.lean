module
public import Silmaril.Formats.Lemon.Table.Construction.Lookahead.Thms
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Defs
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Construction.Default
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.First.Default
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Lookahead.Default
meta import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Read

namespace Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Lookahead

open Silmaril.Formats.Lemon.Table.Construction
open Silmaril.Formats.Lemon.Table.Construction.Lookahead
open Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned (defaultGrammar)
open Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Lookahead.Default (graph cache)

private abbrev lr := Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Construction.defaultWitness
private abbrev first := Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.First.defaultWitness

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000

private theorem items : checkItems defaultGrammar lr first cache 0 lr.rowCount = true := by
  change checkItems defaultGrammar lr first cache 0 867 = true
  refine checkItems_append (left := 64) (right := 803) ?_ ?_
  · replay_source_equality
  refine checkItems_append (left := 64) (right := 739) ?_ ?_
  · replay_source_equality
  refine checkItems_append (left := 64) (right := 675) ?_ ?_
  · replay_source_equality
  refine checkItems_append (left := 64) (right := 611) ?_ ?_
  · replay_source_equality
  refine checkItems_append (left := 64) (right := 547) ?_ ?_
  · replay_source_equality
  refine checkItems_append (left := 64) (right := 483) ?_ ?_
  · replay_source_equality
  refine checkItems_append (left := 64) (right := 419) ?_ ?_
  · replay_source_equality
  refine checkItems_append (left := 64) (right := 355) ?_ ?_
  · replay_source_equality
  refine checkItems_append (left := 64) (right := 291) ?_ ?_
  · replay_source_equality
  refine checkItems_append (left := 64) (right := 227) ?_ ?_
  · replay_source_equality
  refine checkItems_append (left := 64) (right := 163) ?_ ?_
  · replay_source_equality
  refine checkItems_append (left := 64) (right := 99) ?_ ?_
  · replay_source_equality
  refine checkItems_append (left := 64) (right := 35) ?_ ?_
  · replay_source_equality
  replay_source_equality

private theorem suffixes : checkSuffixes defaultGrammar first cache 0 defaultGrammar.rules.size = true := by
  change checkSuffixes defaultGrammar first cache 0 412 = true
  refine checkSuffixes_append (left := 32) (right := 380) ?_ ?_
  · replay_source_equality
  refine checkSuffixes_append (left := 32) (right := 348) ?_ ?_
  · replay_source_equality
  refine checkSuffixes_append (left := 32) (right := 316) ?_ ?_
  · replay_source_equality
  refine checkSuffixes_append (left := 32) (right := 284) ?_ ?_
  · replay_source_equality
  refine checkSuffixes_append (left := 32) (right := 252) ?_ ?_
  · replay_source_equality
  refine checkSuffixes_append (left := 32) (right := 220) ?_ ?_
  · replay_source_equality
  refine checkSuffixes_append (left := 32) (right := 188) ?_ ?_
  · replay_source_equality
  refine checkSuffixes_append (left := 32) (right := 156) ?_ ?_
  · replay_source_equality
  refine checkSuffixes_append (left := 32) (right := 124) ?_ ?_
  · replay_source_equality
  refine checkSuffixes_append (left := 32) (right := 92) ?_ ?_
  · replay_source_equality
  refine checkSuffixes_append (left := 32) (right := 60) ?_ ?_
  · replay_source_equality
  refine checkSuffixes_append (left := 32) (right := 28) ?_ ?_
  · replay_source_equality
  replay_source_equality

private theorem links : checkLinks lr (cache.tables lr.rowCount defaultGrammar.rules.size) graph 0 graph.rowCount = true := by
  change checkLinks lr (cache.tables lr.rowCount defaultGrammar.rules.size) graph 0 867 = true
  refine checkLinks_append (left := 24) (right := 843) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 819) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 795) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 771) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 747) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 723) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 699) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 675) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 651) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 627) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 603) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 579) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 555) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 531) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 507) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 483) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 459) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 435) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 411) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 387) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 363) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 339) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 315) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 291) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 267) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 243) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 219) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 195) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 171) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 147) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 123) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 99) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 75) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 51) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 27) ?_ ?_
  · replay_source_equality
  refine checkLinks_append (left := 24) (right := 3) ?_ ?_
  · replay_source_equality
  replay_source_equality

private theorem propagation : Propagation.checkRows graph 0 graph.rowCount = true := by
  change Propagation.checkRows graph 0 867 = true
  refine Propagation.checkRows_append (left := 24) (right := 843) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 819) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 795) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 771) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 747) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 723) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 699) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 675) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 651) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 627) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 603) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 579) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 555) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 531) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 507) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 483) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 459) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 435) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 411) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 387) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 363) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 339) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 315) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 291) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 267) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 243) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 219) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 195) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 171) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 147) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 123) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 99) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 75) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 51) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 27) ?_ ?_
  · replay_source_equality
  refine Propagation.checkRows_append (left := 24) (right := 3) ?_ ?_
  · replay_source_equality
  replay_source_equality

public theorem default_lookahead (a : Propagation.Address) (bit : Nat) :
    graph.contains a bit = true ↔ Derives defaultGrammar
      Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Construction.defaultWitness
      Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.First.defaultWitness a bit :=
  Lookahead.exact_of_checks rfl items suffixes links propagation a bit

end Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Lookahead
