module

public import Silmaril.SSA.Krishnaswami.Std.HeapAlong.Thms
public import Silmaril.SSA.Krishnaswami.Run.Prefix.Thms

/-!
# An ambiguous location witness

New examples for Neel Krishnaswami's *ssa-v2*, `notes/concurrent/equations.md`
§§4.1 and 4.8. See `NOTICES/KrishnaswamiSSA`. The unrestricted ghost
machine can run these steps. The concurrent machine rejects them.
-/

@[expose] public section

namespace SSA.LawsAudit.Ambiguous

open Ref SSA.Std

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸]

/-- Every location satisfies the assertion on the empty part. -/
noncomputable def blank : Fam 𝔸 𝔸 (Heap 𝔸) :=
  (Assn.emp : Assn (model 𝔸) [.base .loc]).fam PUnit.unit

/-- Exhale the empty part and return its unconstrained witness. -/
noncomputable def ask : (model 𝔸).T 𝔸 := (model 𝔸).exhale (.base .loc) (blank 𝔸)

/-- Observe the empty part and return its unconstrained witness. -/
noncomputable def see : (model 𝔸).T 𝔸 := (model 𝔸).observe (.base .loc) (blank 𝔸)

variable {𝔸}

/-- Keep the witness while removing one cell. -/
noncomputable def early (l : 𝔸) : (model 𝔸).T 𝔸 :=
  (ask 𝔸).bind fun x => (exhaleAnyT l).bind fun _ => Tree.ret x

/-- Ask after removing the cell. The witness family does not mention the cell. -/
noncomputable def late (l : 𝔸) : (model 𝔸).T 𝔸 :=
  (exhaleAnyT l).bind fun _ => ask 𝔸

end SSA.LawsAudit.Ambiguous
