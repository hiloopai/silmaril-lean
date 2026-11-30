module
public import Silmaril.Formats.Lemon.Reader.Defs
public import Silmaril.Formats.Lemon.Table.Source.Defs
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Defs
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Input
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Native

namespace Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned

/-- Exact ASCII source of SQLite's `src/parse.y` at
`1e4e45df2465b56feeccc75f413be502768f95a9`, including its final newline. -/
@[expose] public def sourceText : String :=
  String.join sourceChunks

end Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned
