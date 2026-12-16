module

public import Silmaril.SSA.MixedSafety.Reply.Thms

public section
namespace Silmaril.Proofs.SSA.MixedSafety
open Silmaril.SSA.MixedSafety
open _root_.SSA SSA.Nom SSA.SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 H C Y : Type} [DecidableEq 𝔸] [NomSepAlg 𝔸 H] [NomSepAlg 𝔸 C] [Nominal 𝔸 Y]

omit [DecidableEq 𝔸] in
private theorem smul_empty (π : FinPerm 𝔸) (c : C) : π • c = emp ↔ c = emp :=
  ⟨fun h => smul_left_cancel π (h.trans (NomSepAlg.smul_emp π).symm),
    fun h => by rw [h, NomSepAlg.smul_emp]⟩

theorem liftSet_smul (π : FinPerm 𝔸) (A : Set H) :
    π • {p : H × C | p.1 ∈ A ∧ p.2 = emp} = {p | p.1 ∈ π • A ∧ p.2 = emp} := by
  ext ⟨h, c⟩
  simp only [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_ofPred_eq, Prod.smul_mk, smul_empty]

theorem sliceSet_smul (π : FinPerm 𝔸) (A : Set (H × C)) :
    π • {h : H | (h, emp) ∈ A} = {h | (h, emp) ∈ π • A} := by
  ext h
  simp only [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_ofPred_eq, Prod.smul_mk, NomSepAlg.smul_emp]

end Silmaril.Proofs.SSA.MixedSafety
