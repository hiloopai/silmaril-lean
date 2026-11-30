module
public import Silmaril.Formats.Lemon.Table.Construction.Lookahead.Thms
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Construction.Thms
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.First.Thms
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Lookahead.Default
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Lookahead.Extended
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Lookahead.Default
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Lookahead.Extended

namespace Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Lookahead

open Silmaril.Formats.Lemon
open Silmaril.Formats.Lemon.Table.Construction

/-- Exact propagated lookahead bits for all items of the default profile. -/
public theorem default_lookahead (a : Propagation.Address) (bit : Nat) :
    Default.graph.contains a bit = true ↔
      Table.Construction.Lookahead.Derives defaultGrammar Construction.defaultWitness
        First.defaultWitness a bit :=
  Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Lookahead.default_lookahead a bit

/-- Exact propagated lookahead bits for all items of the extended profile. -/
public theorem extended_lookahead (a : Propagation.Address) (bit : Nat) :
    Extended.graph.contains a bit = true ↔
      Table.Construction.Lookahead.Derives extendedGrammar Construction.extendedWitness
        First.extendedWitness a bit :=
  Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Lookahead.extended_lookahead a bit

public theorem default_source_lookahead :
    ∃ g, (Source.readChunks sourceChunks >>= (Table.elaborate · defaultConfiguration)) = .ok g ∧
      Table.Construction.Exact g Construction.defaultWitness ∧
      Table.Construction.First.Exact g First.defaultWitness ∧
      ∀ a bit, Default.graph.contains a bit = true ↔
        Table.Construction.Lookahead.Derives g Construction.defaultWitness First.defaultWitness a bit :=
  ⟨defaultGrammar, default_source, Construction.default_lr0, First.default_first, default_lookahead⟩

public theorem extended_source_lookahead :
    ∃ g, (Source.readChunks sourceChunks >>= (Table.elaborate · extendedConfiguration)) = .ok g ∧
      Table.Construction.Exact g Construction.extendedWitness ∧
      Table.Construction.First.Exact g First.extendedWitness ∧
      ∀ a bit, Extended.graph.contains a bit = true ↔
        Table.Construction.Lookahead.Derives g Construction.extendedWitness First.extendedWitness a bit :=
  ⟨extendedGrammar, extended_source, Construction.extended_lr0, First.extended_first, extended_lookahead⟩

end Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Lookahead
