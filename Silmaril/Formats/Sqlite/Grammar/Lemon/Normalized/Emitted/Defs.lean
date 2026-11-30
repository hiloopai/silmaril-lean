module
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Defs
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted.Defs

namespace Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted

open Silmaril.Formats.Lemon.Semantics (Policy)
open Silmaril.Formats.Lemon.Table.Runtime (PushControl PushQueries)

@[expose] public section

def Profile.replayQueries : Profile → PushQueries
  | .default => Normalized.defaultQueries
  | .extended => Normalized.extendedQueries

def Profile.replayPolicy : Profile → Policy PushControl
  | .default => Normalized.defaultPolicy
  | .extended => Normalized.extendedPolicy

end

end Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted
