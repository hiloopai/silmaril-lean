module

public import Silmaril.SSA.HavocResponse.Policy.Defs
import Silmaril.Proofs.SSA.HavocResponse.Selection

/-! # Equivariance and stability of selection under precise enlargement -/

public section

namespace SSA.HavocResponse

open Nom
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] {S : Set (Heap 𝔸)}
  {Q : Fam 𝔸 Unit (Heap 𝔸)} {p q : Heap 𝔸}

/-- The filter does not depend on a choice of names. -/
theorem select_smul_mem (π : FinPerm 𝔸) (hp : p ∈ select S) :
    π • p ∈ select (π • S) :=
  Proofs.select_smul_mem π hp

/-- Selection never empties an inhabited predicate. Blocking can still
occur when all selected parts conflict with the surrounding heap. -/
theorem select_nonempty (hp : p ∈ S) : (select S).Nonempty := by
  by_cases h : Selectable S
  · obtain ⟨q, hq, z⟩ := h.1; exact ⟨q, hq, fun _ => z⟩
  · exact ⟨p, hp, fun hs => (h hs).elim⟩

/-- Partial maps that agree on common keys extend to a common heap.
Precision thus admits at most one such part. -/
theorem eq_of_overlap (hd : Q.Determinate) (hp : p ∈ Q.sat ()) (hq : q ∈ Q.sat ())
    (val : ∀ x v w, p.val x = some v → q.val x = some w → v = w) : p = q :=
  Proofs.eq_of_overlap hd hp hq val

theorem unique_zeroed (hd : Q.Determinate) (hp : p ∈ Q.sat ()) (hq : q ∈ Q.sat ())
    (zp : Zeroed p) (zq : Zeroed q) : p = q :=
  Proofs.unique_zeroed hd hp hq zp zq

/-- Once the filter selects a heap, a precise superset selects the same heap. -/
theorem selectable_mono (hs : Selectable S) (h : S ⊆ Q.sat ()) (hd : Q.Determinate) :
    Selectable (Q.sat ()) :=
  Proofs.selectable_mono hs h hd

end SSA.HavocResponse
