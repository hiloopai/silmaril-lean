module
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted.Default.Defs
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted.Extended.Defs
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Defs

@[expose] public section
namespace Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted

open Silmaril.Formats.Lemon.Table (Grammar)
open Silmaril.Formats.Lemon.Table.Runtime.Emitted (PackedSource Snapshot)

/-- Profiles of SQLite revision `1e4e45df2465b56feeccc75f413be502768f95a9`. -/
inductive Profile where
  | default
  | extended

def Profile.source : Profile → PackedSource
  | .default => Default.source
  | .extended => Extended.source

def Profile.normalized : Profile → Snapshot
  | .default => Default.normalized
  | .extended => Extended.normalized

def Profile.grammar : Profile → Grammar
  | .default => Pinned.defaultGrammar
  | .extended => Pinned.extendedGrammar

end Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted
