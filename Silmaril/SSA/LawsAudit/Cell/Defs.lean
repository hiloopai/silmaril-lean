module

public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms
public import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Thms

/-!
# Inhaling a cell at the returned location

Neel Krishnaswami, *ssa-v2*, `notes/concurrent/syntax.md` §3.8.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.LawsAudit.Cell

open SSA.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Interpret the assertion with one parameter, the contents, and one
bound variable, the location. There is no separate `new` binder. -/
noncomputable def atResult (v : Val 𝔸) : Fam 𝔸 𝔸 (Heap 𝔸) :=
  (pt (𝔸 := 𝔸) (Γ := [.base .loc, .base .val]) (.var .z) (.var (.s .z))).fam (PUnit.unit, v)

end SSA.LawsAudit.Cell
