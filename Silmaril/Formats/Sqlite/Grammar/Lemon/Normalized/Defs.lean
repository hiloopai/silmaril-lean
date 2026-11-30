module
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Default
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Extended
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Native

namespace Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized

open Silmaril.Formats.Lemon.Semantics (Policy)
open Silmaril.Formats.Lemon.Table.Runtime (PushControl PushQueries)
open Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned (defaultGrammar extendedGrammar)

@[expose] public section

def defaultPolicy : Policy PushControl := defaultInput.policy defaultGrammar
def extendedPolicy : Policy PushControl := extendedInput.policy extendedGrammar

def defaultQueries : PushQueries := defaultInput.queries defaultGrammar
def extendedQueries : PushQueries := extendedInput.queries extendedGrammar

end

end Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized
