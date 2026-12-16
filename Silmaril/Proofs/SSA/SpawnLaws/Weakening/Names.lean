module

public import Silmaril.SSA.SpawnLaws.Weakening.Defs

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

universe u

open _root_.SSA Nom SepAlg Machine
open scoped Pointwise

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

attribute [local instance] Machine.instNominalPUnit

-- Use a new permutation agreeing with the old one on the tree and the
-- whole state but taking newly allocated names outside the larger reserve.
private theorem extend_perm (π : FinPerm 𝔸) {B F : Finset 𝔸} (hf : Disjoint B F) (C : Finset 𝔸) :
    ∃ σ : FinPerm 𝔸, (∀ a ∈ F, σ a = a) ∧ Disjoint (B.map (π * σ).toEmbedding) C := by
  obtain ⟨σ, fix, dis⟩ := exists_fresh_perm B F (C.map π⁻¹.toEmbedding) hf
  refine ⟨σ, fix, Finset.disjoint_left.mpr ?_⟩
  intro a ha hc
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
  have h : σ b ∈ B.map σ.toEmbedding := Finset.mem_map.mpr ⟨b, hb, rfl⟩
  exact Finset.disjoint_left.mp dis h (mem_map_perm.mpr (by simpa using hc))

variable (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
  {c : Tree S.R X} {h : W} {D C F : Finset 𝔸} {π : FinPerm 𝔸}

include hE hW

-- The simulated configuration has a private reserve of names. Its
-- permutation need only fix the common support of the postconditions.
private theorem lower_safe {Q R : Finset 𝔸 → Set (X × W)}
    (post : ∀ A B (τ : FinPerm 𝔸) x v, F ⊆ A → (∀ a ∈ F, τ a = a) →
      Supports (↑A : Set 𝔸) (Tree.ret x : Tree S.R X) → (τ • x, τ • v) ∈ Q B → (x, v) ∈ R A)
    (fd : F ⊆ D) (fix : ∀ a ∈ F, π a = a) (sup : Supports (↑D : Set 𝔸) c)
    (safe : M.Safe {emp} C (π • c) (π • h) Q) : M.Safe {emp} D c h R := by
  let T := fun (D : Finset 𝔸) (c : Tree S.R X) (h : W) => F ⊆ D ∧ Supports (↑D : Set 𝔸) c ∧
    ∃ (π : FinPerm 𝔸) (C : Finset 𝔸), (∀ a ∈ F, π a = a) ∧ M.Safe {emp} C (π • c) (π • h) Q
  refine ⟨T, ⟨fd, sup, π, C, fix, safe⟩, ?_⟩
  rintro D c h ⟨fd, sup, π, C, fix, safe⟩
  refine ⟨sup, ?_, ?_⟩
  · rintro x rfl
    rw [Tree.smul_ret] at safe
    exact post _ _ π x h fd fix sup safe.ret_mem
  rintro s k g w rfl j jw
  cases join_func j (join_emp h)
  refine ⟨?_, ?_⟩
  · intro a κ eq fault
    have bad : M.Faults c w := ⟨_, _, a, κ, .refl _ _, eq, fault⟩
    exact safe.not_faults hE rfl (join_emp _) (NomSepAlg.join_smul π jw) (bad.smul hE π)
  intro B N c' w' step dis
  have dw : Disjoint B (supp w) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, d, _⟩ := step
    exact d
  obtain ⟨σ, hs, fresh⟩ := extend_perm π (Finset.disjoint_union_right.mpr ⟨dis, dw⟩) C
  have sh : σ • h = h := smul_eq_of_fixes_supp fun a ha =>
    hs a (Finset.mem_union_right _ (by rw [hW _ _ _ jw]; exact Finset.mem_union_left _ ha))
  have sc : σ • c = c := sup σ fun a ha => hs a (Finset.mem_union_left _ ha)
  let τ := π * σ
  have safe' : M.Safe {emp} C (τ • c) (τ • h) Q := by simpa only [τ, mul_smul, sh, sc] using safe
  have next := (safe'.unfold.2.2 _ _ _ _ rfl (join_emp _) (NomSepAlg.join_smul τ jw)).2
  obtain ⟨v, _, k, rfl, jk, jg, ok⟩ := next _ _ _ _ (step.smul hE τ) fresh
  cases join_func jk (join_emp v)
  have j' := NomSepAlg.join_smul τ⁻¹ jg
  rw [inv_smul_smul, inv_smul_smul] at j'
  refine ⟨τ⁻¹ • v, emp, _, rfl, join_emp _, j', fd.trans (Finset.subset_union_left.trans Finset.subset_union_left),
    ?_, τ, C ∪ supp (τ • w) ∪ N.map τ.toEmbedding, ?_, ?_⟩
  · exact supports_mono (Finset.union_subset_union_left Finset.subset_union_left) (step.supports sup)
  · intro a ha
    change π (σ a) = a
    rw [hs a (Finset.mem_union_left _ (fd ha)), fix a ha]
  · simpa only [smul_inv_smul] using ok

theorem lower_thread {t : Th 𝔸 S}
    (sup : Supports (↑D : Set 𝔸) t)
    (safe : M.Safe {emp} C (π • t.1) (π • h) (thPost 𝔸 W)) :
    M.Safe {emp} D t.1 h (thPost 𝔸 W) := by
  refine lower_safe hE hW (F := ∅) ?_ (Finset.empty_subset _) (by simp)
    (fun τ hp => congrArg Subtype.val (sup τ hp)) safe
  intro A B τ x v _ _ _ hv
  change τ • v = emp at hv
  change v = emp
  simpa only [inv_smul_smul, NomSepAlg.smul_emp] using congrArg (τ⁻¹ • ·) hv

theorem lower_region {r : Tree S.R (X × Th 𝔸 S)} {Q : Set (X × W)}
    (sup : Supports (↑D : Set 𝔸) r) (sq : Supports (↑D : Set 𝔸) Q)
    (safe : M.Safe {emp} C r h (spawnPost M {emp} fun _ => Q)) :
    M.Safe {emp} D r h (spawnPost M {emp} fun _ => Q) := by
  have s : M.Safe {emp} C ((1 : FinPerm 𝔸) • r) ((1 : FinPerm 𝔸) • h)
      (spawnPost M {emp} fun _ => Q) := by simpa only [one_smul] using safe
  refine lower_safe hE hW ?_ Finset.Subset.rfl (fun _ _ => rfl) sup s
  rintro A B τ ⟨x, t⟩ v _ fix ret ⟨a, b, j, hx, ht⟩
  have j' := NomSepAlg.join_smul τ⁻¹ j
  rw [inv_smul_smul] at j'
  have hx' := sq.smul_mem (fixes_inv fix) hx
  change (τ⁻¹ • τ • x, τ⁻¹ • a) ∈ Q at hx'
  rw [inv_smul_smul] at hx'
  refine ⟨τ⁻¹ • a, τ⁻¹ • b, j', hx', lower_thread hE hW (π := τ) (C := B)
    (supports_ret_pair ret).2 ?_⟩
  rw [smul_inv_smul]
  exact ht

end Silmaril.SSA.SpawnLaws.Proofs
