module

public import Silmaril.SSA.MixedSafety.Reply.Thms
import Silmaril.Proofs.SSA.MixedSafety.Heap.Set

@[expose] public section
namespace Silmaril.SSA.MixedSafety
open _root_.SSA SSA.Nom SSA.SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 H C Y : Type} [DecidableEq 𝔸] [NomSepAlg 𝔸 H] [NomSepAlg 𝔸 C] [Nominal 𝔸 Y]

theorem liftSet_smul (π : FinPerm 𝔸) (A : Set H) :
    π • {p : H × C | p.1 ∈ A ∧ p.2 = emp} = {p | p.1 ∈ π • A ∧ p.2 = emp} :=
  Proofs.SSA.MixedSafety.liftSet_smul π A

theorem sliceSet_smul (π : FinPerm 𝔸) (A : Set (H × C)) :
    π • {h : H | (h, emp) ∈ A} = {h | (h, emp) ∈ π • A} :=
  Proofs.SSA.MixedSafety.sliceSet_smul π A

/-- Lift an old heap family, demanding empty cells in its witness. -/
def liftHeap (C : Type) [NomSepAlg 𝔸 C] (P : Fam 𝔸 Y H) : Fam 𝔸 Y (H × C) where
  sat y := {p | p.1 ∈ P.sat y ∧ p.2 = emp}
  fs := P.fs.imp fun _ hs π hπ y => by rw [liftSet_smul, hs π hπ]

/-- Restrict membership to exactly the same heap with no cells. -/
def slice (P : Fam 𝔸 Y (H × C)) : Fam 𝔸 Y H where
  sat y := {h | (h, emp) ∈ P.sat y}
  fs := P.fs.imp fun _ hs π hπ y => by rw [sliceSet_smul, hs π hπ]

theorem liftHeap_smul (π : FinPerm 𝔸) (P : Fam 𝔸 Y H) :
    liftHeap C (π • P) = π • liftHeap C P := by
  apply Fam.ext
  funext b
  exact (liftSet_smul π (P.sat (π⁻¹ • b))).symm

theorem liftHeap_only (P : Fam 𝔸 Y H) : HeapOnly (liftHeap C P) := fun _ _ hm => hm.2

theorem slice_liftHeap (P : Fam 𝔸 Y H) : slice (liftHeap C P) = P := by
  ext y h
  exact ⟨And.left, fun hm => ⟨hm, rfl⟩⟩

end Silmaril.SSA.MixedSafety
