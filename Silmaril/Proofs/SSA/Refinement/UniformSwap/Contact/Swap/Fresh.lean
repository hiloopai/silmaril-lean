module

public import Silmaril.SSA.Refinement.UniformSwap.Contact.Swap.Defs

/-!
# Moving a finite family of private atoms to fresh names

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
row 5 and the plan at `153324c3c2e422a8ec4db99276edf78bd1c7926d`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap.Contact

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

variable {p : Part 𝔸 W Fml} {D : Finset 𝔸}

namespace Proofs

variable (H : RunSquare M sem J J' sd c c' τ) (same : SwapInvariant M sem J sd c τ)
  {x : A} {i j : 𝔸}

theorem swap_data (H : RunSquare M sem J J' sd c c' τ) (sub : sd ∪ supp x ⊆ D)
    (add : j ∈ D) (mem : (x, p) ∈ Machine.namesPost J D) (ok : PrivateSwap sd τ x p i j) :
    let y := FinPerm.swap i j • x
    τ y = τ x ∧ (y, p) ∈ Machine.namesPost J D ∧ supp y ⊆ D ∧ PrivateSwap sd τ y p j i := by
  let F := sd ∪ supp (τ x) ∪ supp p
  let π := FinPerm.swap i j
  obtain ⟨sx, hi⟩ := Finset.mem_sdiff.mp ok.1
  have jx : j ∉ supp x := fun h => ok.2 (Finset.mem_union_left _ h)
  have hj : j ∉ F := fun h => ok.2 (Finset.mem_union_right _ h)
  have fixed : ∀ k ∈ F, π k = k := fun k h =>
    FinPerm.swap_apply_of_ne_of_ne (fun e => hi (e ▸ h)) (fun e => hj (e ▸ h))
  have params : ∀ k ∈ sd, π k = k := fun k h => fixed k (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have part : π • p = p := smul_eq_of_fixes_supp fun k h => fixed k (Finset.mem_union_right _ h)
  have image : τ (π • x) = τ x := (H.hτs π params x).symm.trans
    (smul_eq_of_fixes_supp fun k h => fixed k (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  have js : j ∈ supp (π • x) := by
    rw [supp_smul]
    exact Finset.mem_map.mpr ⟨i, sx, FinPerm.swap_apply_left _ _⟩
  have ni : i ∉ supp (π • x) := by
    rw [supp_smul]
    rintro h
    obtain ⟨k, hk, e⟩ := Finset.mem_map.mp h
    exact jx (π.injective (e.trans (FinPerm.swap_apply_right _ _).symm) ▸ hk)
  refine ⟨image, ⟨part ▸ H.stable π params x p mem.1, mem.2⟩, ?_, ?_⟩
  · rw [supp_smul]
    intro k hk
    obtain ⟨l, hl, rfl⟩ := Finset.mem_map.mp hk
    by_cases hit : l = i
    · subst l
      exact (FinPerm.swap_apply_left i j).symm ▸ add
    exact (FinPerm.swap_apply_of_ne_of_ne hit (show l ≠ j from fun e => jx (e ▸ hl))).symm ▸
      sub (Finset.mem_union_right _ hl)
  change PrivateSwap sd τ (π • x) p j i
  unfold PrivateSwap privateNames
  rw [image]
  exact ⟨Finset.mem_sdiff.mpr ⟨js, hj⟩, fun h => (Finset.mem_union.mp h).elim ni hi⟩

include H in
/-- Thread the reservation through the swaps in order. Each new
atom avoids the entire reservation, including all previous probes. -/
theorem freshen_by {G : Finset 𝔸} (C : Finset 𝔸 → Finset 𝔸 → A → A → Prop)
    (id : ∀ D x, sd ∪ supp x ⊆ D → (x, p) ∈ Machine.namesPost J D → C D D x x)
    (chain : ∀ D U V x y z, U ⊆ V → C D U x y → C U V y z → C D V x z)
    (one : ∀ D x i j, G ⊆ D → i ∉ G → j ∉ D → sd ∪ supp x ⊆ D →
      (x, p) ∈ Machine.namesPost J D → PrivateSwap sd τ x p i j →
      C D (insert j D) x (FinPerm.swap i j • x))
    (I : Finset 𝔸) {F : Finset 𝔸} (bound : sd ∪ supp (τ x) ∪ supp p ⊆ F)
    (cover : supp x ⊆ F ∪ I) (sub : F ⊆ D) (hx : supp x ⊆ D) (mem : (x, p) ∈ J) (keep : G ⊆ F) :
    ∃ R y, Disjoint R D ∧ τ y = τ x ∧ (y, p) ∈ J ∧ supp y ⊆ F ∪ R ∧ C D (D ∪ R) x y := by
  have sdF : sd ⊆ F := (Finset.subset_union_left.trans Finset.subset_union_left).trans bound
  have sp : supp p ⊆ D := (Finset.subset_union_right.trans bound).trans sub
  induction I using Finset.induction_on generalizing F D x with
  | empty =>
    refine ⟨∅, x, Finset.disjoint_empty_left _, rfl, mem, cover, ?_⟩
    rw [Finset.union_empty]
    exact id _ _ (Finset.union_subset (sdF.trans sub) hx) ⟨mem, sp⟩
  | @insert i I _ ih =>
    have rest : ∀ k ∈ supp x, k ≠ i → k ∈ F ∪ I := fun k kx ne =>
      (Finset.mem_union.mp (cover kx)).elim (Finset.mem_union_left _) fun h =>
        Finset.mem_union_right _ ((Finset.mem_insert.mp h).resolve_left ne)
    by_cases hit : i ∈ supp x ∧ i ∉ F
    swap
    · apply ih bound _ sub hx mem keep sdF sp
      intro k kx
      by_cases e : k = i
      · subst k
        exact Finset.mem_union_left _ (by by_contra no; exact hit ⟨kx, no⟩)
      exact rest k kx e
    obtain ⟨j, jD⟩ := Infinite.exists_notMem_finset D
    let y := FinPerm.swap i j • x
    have ok : PrivateSwap sd τ x p i j :=
      ⟨Finset.mem_sdiff.mpr ⟨hit.1, fun h => hit.2 (bound h)⟩, fun h =>
        jD (Finset.union_subset hx (bound.trans sub) h)⟩
    have dv : D ⊆ insert j D := Finset.subset_insert _ _
    have fv : F ⊆ insert j F := Finset.subset_insert _ _
    have args := Finset.union_subset (sdF.trans sub) hx
    obtain ⟨eq, my, sy, _⟩ := swap_data H (args.trans dv) (Finset.mem_insert_self _ _) ⟨mem, sp.trans dv⟩ ok
    have by' : sd ∪ supp (τ y) ∪ supp p ⊆ insert j F := by rw [eq]; exact bound.trans fv
    have cy : supp y ⊆ insert j F ∪ I := by
      rw [show y = FinPerm.swap i j • x from rfl, supp_smul, Finset.insert_union]
      intro k hk
      obtain ⟨l, hl, rfl⟩ := Finset.mem_map.mp hk
      change FinPerm.swap i j l ∈ insert j _
      by_cases e : l = i
      · subst l
        rw [FinPerm.swap_apply_left]
        exact Finset.mem_insert_self _ _
      rw [FinPerm.swap_apply_of_ne_of_ne e (show l ≠ j from fun h => jD (h ▸ hx hl))]
      exact Finset.mem_insert_of_mem (rest l hl e)
    obtain ⟨R, z, apart, eq', mz, sz, cmp⟩ := ih by' cy (Finset.insert_subset_insert j sub)
      sy my.1 (keep.trans fv) (sdF.trans fv) (sp.trans dv)
    refine ⟨insert j R, z, Finset.disjoint_insert_left.mpr ⟨jD, apart.mono_right dv⟩,
      eq'.trans eq, mz, ?_, ?_⟩
    · rwa [Finset.union_insert, ← Finset.insert_union]
    rw [Finset.union_insert, ← Finset.insert_union]
    exact chain _ _ _ _ _ _ Finset.subset_union_left
      (one D x i j (keep.trans sub) (fun h => hit.2 (keep h)) jD args ⟨mem, sp⟩ ok) cmp

include H same in
/-- Freshen one atom at a time. Both orders continue to hold at
every larger reservation, including the probes chosen later. -/
theorem freshen (I : Finset 𝔸) {F : Finset 𝔸} (bound : sd ∪ supp (τ x) ∪ supp p ⊆ F)
    (cover : supp x ⊆ F ∪ I) (sub : F ⊆ D) (hx : supp x ⊆ D) (mem : (x, p) ∈ J) :
    ∃ R y, Disjoint R D ∧ τ y = τ x ∧ (y, p) ∈ J ∧ supp y ⊆ F ∪ R ∧
      ∀ U, D ∪ R ⊆ U → EquivRet M sem U (Tree.dagger c x) (Tree.dagger c y) p := by
  let C := fun (_ V : Finset 𝔸) (a b : A) => ∀ U, V ⊆ U → EquivRet M sem U (Tree.dagger c a) (Tree.dagger c b) p
  apply freshen_by H C _ _ _ I bound cover sub hx mem (Finset.empty_subset _)
  · intro V a arg e U vu
    obtain ⟨base, sa⟩ := Finset.union_subset_iff.mp (arg.trans vu)
    have h := LeR.refl (H.toUnifHypR.valid_dagger base (Machine.supports_ret_of_supp sa) ⟨e.1, e.2.trans vu⟩)
    exact ⟨h, h⟩
  · intro _ V W _ _ _ vw a b U wu
    exact ⟨(a U (vw.trans wu)).1.trans (b U wu).1, (b U wu).2.trans (a U (vw.trans wu)).2⟩
  · intro V a i j _ _ _ arg e ok U h
    have vu := (Finset.subset_insert j V).trans h
    exact same U a p i j (arg.trans vu) (h (Finset.mem_insert_self _ _)) ⟨e.1, e.2.trans vu⟩ ok

end Proofs
end SSA.Pool.UniformSwap.Contact
