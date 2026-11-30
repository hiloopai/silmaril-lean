module
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Defs
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Source

namespace Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned

open Silmaril.Formats.Lemon

/-- Reading the pinned source chunks and elaborating with no feature macros
produces the full default grammar and metadata. -/
public theorem default_source :
    (Source.readChunks sourceChunks >>= (Table.elaborate · defaultConfiguration)) =
      .ok defaultGrammar :=
  Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.default_source

/-- Reading the same source chunks with the extended configuration produces
the full extended grammar, retaining source occurrence IDs across profiles. -/
public theorem extended_source :
    (Source.readChunks sourceChunks >>= (Table.elaborate · extendedConfiguration)) =
      .ok extendedGrammar :=
  Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.extended_source

end Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned
