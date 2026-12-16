module

public import Silmaril.SSA.Refinement.OpenLock.Defs

/-! Name support of the two lock tests, including the single offered label. -/

public section

namespace SSA.Refinement.OpenLock.Proofs

universe u
open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} {K H D : Finset A} {R : F} {ℓ m t : A} {sem : F → Set (Part A W F)}

omit [Infinite A] in
private theorem keys_supported {B : Type u} [MulAction (FinPerm A) B] {f : A → B}
    (sub : K ⊆ D) (hf : ∀ k ∈ K, Supports (↑D : Set A) (f k)) :
    Supports (↑D : Set A) (onKeys K f) := by
  intro π fix
  apply FMap.ext_val
  funext k
  by_cases hk : k ∈ K
  · have val : (onKeys K f).val k = some (f k) := ite_eq_left hk
    simpa [fix k (sub hk), hf k hk π fix, val] using FMap.smul_val_of_some π val
  · have no : π⁻¹ k ∉ K := by
      intro h
      have eq := fix _ (sub h)
      rw [FinPerm.apply_inv_self] at eq
      exact hk (eq.symm ▸ h)
    simp [FMap.smul_val, onKeys, hk, no]

theorem shares_names (sub : K ⊆ D) (hR : supp R ⊆ D) :
    supp (shares W K H R) ⊆ D := by
  apply supp_subset
  refine supports_pair (fun π _ => NomSepAlg.smul_emp π)
    (supports_pair FMap.supports_empty (supports_pair (keys_supported sub ?_) FMap.supports_empty))
  intro k _ π fix
  exact LCell.ext rfl rfl (supports_iff_supp.mpr hR π fix)

theorem table_names (sub : K ⊆ D) (hR : supp R ⊆ D) :
    Supports (↑D : Set A) (table W K H R) := by
  refine Tbl.supports_iff.mpr ⟨keys_supported sub ?_, FMap.supports_empty⟩
  intro k _
  refine supports_pair (supports_iff_supp.mpr hR) ?_
  intro π _
  by_cases h : k ∈ H <;> simp [h, NomSepAlg.smul_emp]

variable [Nominal A X]

theorem contender_named {g g' : Part A W F} (hg : supp g ⊆ D) (hg' : supp g' ⊆ D)
    (hl : ℓ ∈ D) : (contender X ℓ g g').Named D := by
  constructor
  · intro π fix q
    change (if q.down then g' else g) = π • (if q.down then g' else g)
    cases q.down
    · exact (supports_iff_supp.mpr hg π fix).symm
    · exact (supports_iff_supp.mpr hg' π fix).symm
  · rintro π fix _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, by simp, by simp, by simp [fix ℓ hl, NomSepAlg.smul_emp], rfl⟩
  · rintro _ _ _ _ _ _ ⟨_, _, rfl, rfl, _⟩
    exact Finset.Subset.refl _
  · rintro s _ _ _ _ _ _ sub _ ⟨_, _, rfl, _, rfl, _⟩
    refine ⟨fun _ _ => rfl, fun π fix => ?_⟩
    have fixed := fix ℓ (Finset.mem_union_left _ (Finset.mem_union_left _ (sub hl)))
    simp [fixed, NomSepAlg.smul_emp]
  · rintro _ _ _ _ _ _ ⟨_, _, rfl, _, rfl, _⟩
    exact Finset.Subset.refl _

theorem rival_start (ht : t ∈ D) (sub : {ℓ, m} ⊆ D) (hR : supp R ⊆ D) :
    Start (rival W X ℓ m R) D (table W {ℓ, m} {m} R) t (shares W {ℓ, m} ∅ R) none ⟨false⟩ :=
  ⟨contender_named (shares_names sub hR) (shares_names sub hR) (sub (Finset.mem_insert_self ..)),
    ht, table_names sub hR, shares_names sub hR, fun _ h => (by cases h), fun _ _ => rfl⟩

theorem holder_start (ht : t ∈ D) (sub : {ℓ} ⊆ D) (hR : supp R ⊆ D) :
    Start (holder W X ℓ R) D (table W {ℓ} {ℓ} R) t (shares W {ℓ} ∅ R) none PUnit.unit :=
  ⟨Pool.Env.still_named (shares_names sub hR), ht, table_names sub hR, shares_names sub hR,
    fun _ h => (by cases h), fun _ _ => rfl⟩

end SSA.Refinement.OpenLock.Proofs
