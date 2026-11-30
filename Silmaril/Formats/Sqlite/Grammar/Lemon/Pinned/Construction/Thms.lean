module
public import Silmaril.Formats.Lemon.Table.Construction.Witness.Thms
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Thms
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Construction.Default
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Construction.Extended
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Construction.Default
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Construction.Extended

namespace Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Construction

open Silmaril.Formats.Lemon
open Table.Construction

/-- Exact reachable LR(0) graph for the default pinned SQLite grammar. -/
public theorem default_lr0 : Exact defaultGrammar defaultWitness :=
  Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Construction.default_lr0

/-- Exact reachable LR(0) graph for the extended pinned SQLite grammar. -/
public theorem extended_lr0 : Exact extendedGrammar extendedWitness :=
  Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Construction.extended_lr0

/-- The default certificate applies to the grammar read from the pinned source. -/
public theorem default_source_lr0 :
    ∃ g, (Source.readChunks sourceChunks >>= (Table.elaborate · defaultConfiguration)) = .ok g ∧
      Exact g defaultWitness :=
  ⟨defaultGrammar, default_source, default_lr0⟩

/-- The extended certificate applies to the grammar read from the pinned source. -/
public theorem extended_source_lr0 :
    ∃ g, (Source.readChunks sourceChunks >>= (Table.elaborate · extendedConfiguration)) = .ok g ∧
      Exact g extendedWitness :=
  ⟨extendedGrammar, extended_source, extended_lr0⟩

end Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Construction
