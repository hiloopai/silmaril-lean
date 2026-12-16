module

public import Silmaril.SSA.LawsAudit.Cell.Defs
import Silmaril.Proofs.SSA.LawsAudit.Cell.Thms

/-!
# When one inhale is an allocation

New proofs for Neel Krishnaswami's *ssa-v2*, `notes/concurrent/syntax.md`
§3.8. The two-step representation in `equations.md` §4.8 uses `new`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.LawsAudit.Cell

open Nom SepAlg Ref SSA.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Exactly the allocations and the public names carried by the contents
that are free as keys. The latter results have no bound name. -/
theorem outcomes (v : Val 𝔸) (w : Heap 𝔸) (o : Res 𝔸 (𝔸 × Heap 𝔸)) :
    o ∈ inhaleSet (atResult v) w ↔
      (∃ a, a ∉ supp w ∧ a ∉ supp v ∧ o = Res.mk {a} (a, w.set a v)) ∨
      (∃ a ∈ supp v, a ∉ w.dom ∧ o = Res.mk ∅ (a, w.set a v)) :=
  Proofs.outcomes v w o

/-- Exact equality of the nominal step sets at a standard heap. Numeric
contents always pass. A stored name must already be an allocated key. -/
theorem alloc_iff (v : Val 𝔸) (w : Heap 𝔸) :
    (mach 𝔸).step ⟨SEOp.alloc, v⟩ w = some (inhaleSet (atResult v) w) ↔ supp v ⊆ w.dom :=
  Proofs.alloc_iff v w

end SSA.LawsAudit.Cell
