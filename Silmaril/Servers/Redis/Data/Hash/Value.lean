module

public import Silmaril.Servers.Redis.Syntax.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.Data

/-- A stored hash has at least one field and distinct field names. The list
represents the bindings, independently of the server's iteration order. -/
structure HashValue where
  entries : List (Bytes × Bytes)
  nonempty : entries ≠ []
  distinct : entries.Pairwise (fun a b => a.1 ≠ b.1)
  deriving DecidableEq, Repr

end Silmaril.Servers.Redis.Data
