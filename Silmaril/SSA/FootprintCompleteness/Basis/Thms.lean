module

public import Silmaril.SSA.FootprintCompleteness.Defs
import Silmaril.Proofs.SSA.FootprintCompleteness.Basis

/- New proofs for Neel Krishnaswami’s ssa-v2, lab-assertions.md §6.4 (C2).
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.FootprintCompleteness

open Nom SepAlg Ref SSA.Std HeapTypicality VectorTypicality
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

/-- Finite heaps always contain a minimal admissible subheap. -/
theorem minimal_exists {P : Assn (model N) Γ} {γ : (model N).env Γ} {w : Heap N}
    (hw : w ∈ P.sat γ) : ∃ h g, MinimalInput P γ h ∧ Join h g w :=
  Proofs.minimal_exists hw

/-- Sharp criterion. The uniform bound is needed only on minimal
admissible inputs, even for a precondition that is not upward closed. -/
theorem based_iff_minimal (k : ℕ) (P : Assn (model N) Γ) :
    Based k P ↔ ∀ γ w, MinimalInput P γ w → w.dom.card ≤ k :=
  Proofs.based_iff_minimal k P

/-- The upward closure of a named assertion always has a bounded basis. -/
theorem based_star_top {C : Assn (model N) Γ} (hc : Named C) :
    ∃ k, Based k (C.star .top) :=
  Proofs.based_star_top hc

end SSA.FootprintCompleteness
