module
public import Silmaril.Formats.Lemon.Table.Construction.First.Thms
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Thms
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.First.Default
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.First.Extended
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.First.Default
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.First.Extended

namespace Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.First

open Silmaril.Formats.Lemon
open Table.Construction.First

/-- Exact nullable and FIRST sets for the default pinned SQLite grammar. -/
public theorem default_first : Exact defaultGrammar defaultWitness :=
  Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.First.default_first

/-- Exact nullable and FIRST sets for the extended pinned SQLite grammar. -/
public theorem extended_first : Exact extendedGrammar extendedWitness :=
  Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.First.extended_first

public theorem default_source_first :
    ∃ g, (Source.readChunks sourceChunks >>= (Table.elaborate · defaultConfiguration)) = .ok g ∧
      Exact g defaultWitness :=
  ⟨defaultGrammar, default_source, default_first⟩

public theorem extended_source_first :
    ∃ g, (Source.readChunks sourceChunks >>= (Table.elaborate · extendedConfiguration)) = .ok g ∧
      Exact g extendedWitness :=
  ⟨extendedGrammar, extended_source, extended_first⟩

end Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.First
