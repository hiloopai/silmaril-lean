module

public import Silmaril.SSA.BasePreservation.Escape.Thms

/-! A fixed variable sort for testing weakening in Neel Krishnaswami's *ssa-v2*.
See `NOTICES/KrishnaswamiSSA` and `notes/lab-assertions-theory.md` §1.3. -/

@[expose] public section

namespace SSA.BasePreservation.Endpoints

open SSA.Std

/-- A heap value, thread id or lock. The pure pointer constructor also embeds a location. -/
abbrev slot : sig.Ty := .sum (.base .val) (.sum (.base .tid) (.base .lck))

end SSA.BasePreservation.Endpoints
