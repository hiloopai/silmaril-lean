module

public import Silmaril.Servers.Redis.Syntax.Defs
import Silmaril.Proofs.Servers.Redis.Syntax

public section

namespace Silmaril.Servers.Redis.Syntax

/-- The argument parser accepts exactly the grammar and returns its parse tree. -/
theorem parse_iff (argv : List Bytes) (command : Command) :
    parse argv = .ok command ↔ Parses argv command :=
  Proofs.Servers.Redis.parse_iff argv command

end Silmaril.Servers.Redis.Syntax
