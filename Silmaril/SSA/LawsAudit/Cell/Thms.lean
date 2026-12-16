module

public import Silmaril.SSA.LawsAudit.Cell.Defs
public import Silmaril.SSA.BaseObservations.Names.Thms
import Silmaril.Proofs.SSA.LawsAudit.Cell.Thms

/-!
# Fresh keys in the standard heap

New proofs for Neel Krishnaswami's *ssa-v2*, `notes/concurrent/syntax.md`
§§1.3 and 3.8. The two-step representation in `equations.md` §4.8 uses `new`.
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

/-- On finite heaps, strict exactness of an extension-closed assertion
forces emptiness. Testing whether each key is owned already suffices. -/
theorem exact_upward_empty (P : Set (Heap 𝔸)) (up : star P Set.univ ⊆ P)
    (test : ∀ a : 𝔸, (∀ h ∈ P, a ∈ h.dom) ∨ (∀ h ∈ P, a ∉ h.dom)) : P = ∅ :=
  Proofs.exact_upward_empty P up test

end SSA.LawsAudit.Cell
