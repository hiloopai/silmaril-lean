module

public import Silmaril.SSA.WitnessPackets.Fresh.Defs
import Silmaril.SSA.AllocationFreshness.Support.Thms

/-! Counting the exceptional addresses for a fresh packet.
Independent extension of Neel Krishnaswami's *ssa-v2*.
See `NOTICES/KrishnaswamiSSA`. -/

public noncomputable section
namespace SSA.WitnessPackets.Fresh.Proofs
open Ref SSA.Std Nom RecordSaturation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Y : sig.Ty}
    {P : Assn (model N) (A :: Y :: Γ)}

private theorem supply (h : Outside P) {γ : (model N).env Γ} {x : (model N).ty A} {w : Heap N}
    (p : w ∈ (hidden P).sat (γ, x)) {k : N} (hk : k ∉ supp ((γ, x), w)) :
    ∃ y, k ∈ supp (𝔸 := N) y ∧ w ∈ P.sat ((γ, y), x) := by
  obtain ⟨y, hy, hs⟩ := h γ x w p
  obtain ⟨a, ay, ha⟩ := Finset.not_subset.mp hs
  let π := FinPerm.swap a k
  have fixed : π • ((γ, x), w) = ((γ, x), w) :=
    smul_eq_of_fixes_supp (fun b e => FinPerm.swap_apply_of_ne_of_ne
      (fun t => ha (t ▸ e)) (fun t => hk (t ▸ e)))
  change ((π • γ, π • x), π • w) = ((γ, x), w) at fixed
  obtain ⟨gx, fw⟩ := Prod.mk.inj fixed
  obtain ⟨fg, fx⟩ := Prod.mk.inj gx
  have q := P.smul_mem π _ _ hy
  change π • w ∈ P.sat ((π • γ, π • y), π • x) at q
  rw [fg, fx, fw] at q
  refine ⟨π • y, ?_, q⟩
  rw [← map_supp]
  exact Finset.mem_map.mpr ⟨a, ay, FinPerm.swap_apply_left ..⟩

theorem enough_iff :
    (∃ Z, Enough P Z) ↔ Outside P ∧
      ∃ n, ∀ γ x w, w ∈ (hidden P).sat (γ, x) → (exceptions P γ x w).card ≤ n := by
  classical
  constructor
  · rintro ⟨Z, s⟩
    obtain ⟨n, size⟩ := AllocationFreshness.context_bound (N := N) (Z :: A :: Γ)
    constructor
    · intro γ x w p
      obtain ⟨z, f⟩ := s γ x w p
      obtain ⟨k, no⟩ := Infinite.exists_notMem_finset (supp ((γ, x), z) ∪ w.dom ∪ supp ((γ, x), w))
      obtain ⟨y, t, r⟩ := f k (fun a => no (Finset.mem_union_left _ a))
      exact ⟨y, r, fun e => no (Finset.mem_union_right _ (e t))⟩
    · refine ⟨n, fun γ x w p => ?_⟩
      obtain ⟨z, f⟩ := s γ x w p
      apply le_trans (Finset.card_le_card ?_) (size ((γ, x), z))
      intro k e
      obtain ⟨i, r⟩ := Finset.mem_filter.mp e
      by_contra no
      exact r (f k (fun m => (Finset.mem_union.mp m).elim no
        (fun b => (Finset.mem_sdiff.mp i).2 (Finset.mem_union_right _ b))))
  · rintro ⟨out, n, bound⟩
    obtain ⟨Z, mask⟩ := AllocationFreshness.covering_type (N := N) n
    refine ⟨Z, fun γ x w p => ?_⟩
    obtain ⟨z, h⟩ := mask _ (bound γ x w p)
    refine ⟨z, fun k hk => ?_⟩
    by_cases f : k ∈ supp ((γ, x), w)
    · rw [supp_prod] at hk f
      by_contra no
      have m : k ∈ externalNames γ x w := by
        simp only [externalNames, Finset.mem_sdiff, Finset.mem_union] at *
        tauto
      exact hk (Finset.mem_union_left _ (Finset.mem_union_right _ (h (Finset.mem_filter.mpr ⟨m, no⟩))))
    · exact supply out p f

end SSA.WitnessPackets.Fresh.Proofs
