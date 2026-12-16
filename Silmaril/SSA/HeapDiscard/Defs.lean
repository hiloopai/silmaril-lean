module

public import Silmaril.SSA.HeapLocal.Monad.Defs

/-!
# Discarding a local footprint

Neel Krishnaswami, `notes/heap-monad.md`, §4.3, final remark.
See NOTICES/KrishnaswamiSSA. These proofs are new to Silmaril.
-/

@[expose] public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA _root_.SSA.Nom HeapSlice

variable {A H : Type} [DecidableEq A] [NomSepAlg A H] [Store A H]

theorem domain_emp : domain A (SepAlg.emp : H) = ∅ :=
  disjoint_self.mp (Store.join_iff.mp (SepAlg.join_emp (SepAlg.emp : H))).1

variable [Infinite A]

/-- A successful computation with no remaining owned cells or values. -/
def relinquish (b : Bool) (h : H) : T b (HeapSlice.unit A H) :=
  ⟨h, Out.ok (X := (HeapSlice.unit A H).carrier) ∅ (), .success (X := HeapSlice.unit A H) ∅ () (by
    change domain A (SepAlg.emp : H) \ ∅ ⊆ domain A h
    simp [domain_emp])⟩

/-- Return the separating unit and relinquish exactly the owned heap.
The initial footprint is preserved by the arrow in the slice. -/
def discard (b : Bool) (X : Family A H) : Hom X (T b (HeapSlice.unit A H)) where
  toFun x := relinquish b (X.fp x)
  map_smul π x := Local.ext (X.fp_smul π x) (by
    change Out.ok (𝔸 := A) ∅ (() : HeapSlice.unit A H) = π • Out.ok ∅ (() : HeapSlice.unit A H)
    rw [Out.smul_ok, Finset.map_empty])
  map_fp _ := rfl

end Silmaril.SSA.HeapLocal
