module

public import Silmaril.SSA.WitnessPackets.Names.Defs
public import Silmaril.SSA.WitnessPackets.Thms
import Silmaril.SSA.RecordBasis.Thms

/-! Exact key supply on the basis of the hidden entry. -/

public section

namespace SSA.WitnessPackets.Proofs

open Ref Nom SSA.Std SepAlg HeapTypicality RecordSaturation RecordBasis BaseRuleRepair

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
  {A Y : sig.Ty} {P : Assn (model N) (A :: Y :: Γ)}

theorem extend {γ : (model N).env Γ} {x : (model N).ty A} {w : Heap N}
    (h : ∀ p ∈ (basis (hidden P)).sat (γ, x), Supplies P γ x p)
    (hw : w ∈ (hidden P).sat (γ, x)) (K : Finset N) (size : K.card = missing γ x)
    (fresh : Disjoint K (supp (γ, x) ∪ w.dom)) :
    ∃ y : (model N).ty Y, K ⊆ supp y ∧ w ∈ (P.star .top).sat ((γ, y), x) := by
  obtain ⟨p, f, hp, _, j⟩ := basis_covers (hidden P) _ hw
  have inc : supp (γ, x) ∪ p.dom ⊆ supp (γ, x) ∪ w.dom :=
    Finset.union_subset_union (Finset.Subset.refl _) (by rw [Heap.join_dom j]; exact Finset.subset_union_left)
  obtain ⟨y, hy, py⟩ := h p hp K size (fresh.mono_right inc)
  exact ⟨y, hy, p, f, py, trivial, j⟩

theorem at_basis {γ : (model N).env Γ} {x : (model N).ty A} {w : Heap N} {y : (model N).ty Y}
    (hw : w ∈ (basis (hidden P)).sat (γ, x)) (hy : w ∈ (P.star .top).sat ((γ, y), x)) :
    w ∈ P.sat ((γ, y), x) := by
  obtain ⟨p, f, hp, _, j⟩ := hy
  have e : f = emp := by
    by_contra ne
    exact hw.2 ⟨p, f, ⟨y, hp⟩, ⟨trivial, ne⟩, j⟩
  subst f
  exact join_cancel j (join_emp w) ▸ hp

theorem spare_iff_basis :
    SpareNames P ↔ ∀ γ x w, w ∈ (basis (hidden P)).sat (γ, x) → Supplies P γ x w := by
  refine ⟨?_, fun h γ x _ hw => extend (h γ x) hw⟩
  intro h γ x w hw K size fresh
  obtain ⟨y, hy, py⟩ := h γ x w hw.1 K size fresh
  exact ⟨y, hy, at_basis hw py⟩

end SSA.WitnessPackets.Proofs
