module

public import Silmaril.SSA.AtomicMigration.Defs

/-! Comparing atomic allocation before and after Neel Krishnaswami's
change of the knowledge clause in *ssa-v2*, concurrent/ra/cas.md §3.4. -/

public section
namespace SSA.AtomicMigration.Proofs

open Nom SepAlg RAV Atomic
open scoped Pointwise ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A]

theorem meaning_smul (π : FinPerm A) {a : A} {V : RA.View A} {p : APart A A A}
    (h : p ∈ meaning a V) : π • p ∈ meaning (π • a) (π • V) := by
  change p = emp at h
  change π • p = emp
  rw [h, NomSepAlg.smul_emp]

theorem old_triple_iff (s : Finset A) :
    ATriple meaning family s (fun _ => {emp}) (allocate A) (fun _ _ => Set.univ) ↔
      s.Nonempty := by
  constructor
  · intro h
    have hs := h s RA.View.zero emp Finset.Subset.rfl (by simp [RA.View.supp_zero]) rfl
    obtain ⟨a, ha, _⟩ := (aSafe_allocAt_iff599.mp hs).2.2
    exact ⟨a, by simpa only [supp_name, Finset.singleton_subset_iff] using ha⟩
  · rintro ⟨a, ha⟩
    have hk : supp (𝔸 := A) a ⊆ s := by simpa only [supp_name, Finset.singleton_subset_iff] using ha
    have ht := ATriple.allocAt (app := family) monotone (w := .num 0) hk
      (fun v => precise (family a v)) (by simp [Val.supp_num])
    exact ht.conseq Finset.Subset.rfl (fun _ => subset_rfl) (fun _ _ => Set.subset_univ _)

theorem old_safe_iff (D : Finset A) :
    ASafe599 meaning family (fun _ => Set.univ) (fun _ => ∅)
      D RA.View.zero (allocate A) emp ↔ D.Nonempty := by
  constructor
  · intro hs
    obtain ⟨a, ha, _⟩ := (aSafe_allocAt_iff599.mp hs).2.2
    exact ⟨a, by simpa only [supp_name, Finset.singleton_subset_iff] using ha⟩
  · intro h
    exact (old_triple_iff D).2 h D RA.View.zero emp Finset.Subset.rfl (by simp [RA.View.supp_zero]) rfl

theorem new_triple (s : Finset A) :
    Protocols.ATriple meaning family s (fun _ => {emp}) (allocate A)
      (fun _ _ => Set.univ) := by
  obtain ⟨a, _⟩ := Infinite.exists_notMem_finset s
  have h := Protocols.ATriple.allocAt (app := family) monotone (s := s) (w := .num 0)
    (fun v => precise (family a v)) (by simp [Val.supp_num])
  exact h.conseq Finset.Subset.rfl (fun _ => subset_rfl) (fun _ _ => Set.subset_univ _)

theorem forget_differs :
    (Protocols.allocAtCl (meaning (A := A)) family).Forget ∧
      ¬ (allocAtCl599 (meaning (A := A)) family).Forget := by
  refine ⟨allocAtCl_forget (fun π _ _ _ h => meaning_smul π h) family_smul, ?_⟩
  intro h
  obtain ⟨a, _⟩ := Infinite.exists_notMem_finset (∅ : Finset A)
  have h₁ : (allocAtCl599 (meaning (A := A)) family).holds
      (.num 0) (∅ ∪ {a}) RA.View.zero emp (fun _ _ _ _ => True) :=
    ⟨a, by simp [supp_name], fun v => precise (family a v), emp, emp, join_emp emp,
      fun _ _ _ _ => ⟨rfl, fun _ _ => trivial⟩⟩
  obtain ⟨b, hb, _⟩ := h (D := ∅) (s := {a}) (v := .num 0) (V := RA.View.zero) (p := emp)
    (le_of_eq (Val.supp_num 0)) (le_of_eq RA.View.supp_zero) (le_of_eq supp_emp)
    (fun _ _ _ _ _ _ _ => trivial) h₁
  simp only [supp_name, Finset.singleton_subset_iff, Finset.notMem_empty] at hb

variable {Fam Fml X : Type} [Nominal A Fam] [Nominal A Fml] [Nominal A X]
  {semR : RSem A (CMem A Fam) Fml} {app : Fam → Val A → Fml}
  {D : Finset A} {V : RA.View A} {p : APart A Fam Fml}
  {c : Tree (thrSigF A Fml (Atomic.asig A)).R X}

theorem allocation {v : Val A} {K : XCont A (CMem A Fam) Fml A}
    (h : allocAtHolds599 semR app v D V p K) :
    Protocols.allocAtHolds semR app v D V p K := by
  obtain ⟨Q, hQ, hp, pQ, p₀, hj, h⟩ := h
  intro l hl t ht
  refine ⟨Q, hp, pQ, p₀, hj, ?_⟩
  rw [Finset.union_eq_left.mpr hQ]
  exact h l hl t ht

theorem safe {Q : RPostQ A (CMem A Fam) Fml X} {Sp : RPostS A (CMem A Fam) Fml}
    (h : ASafe599 semR app Q Sp D V c p) :
    Protocols.ASafe semR app Q Sp D V c p := by
  refine RSafeX.coind (R := ASafe599 semR app) ?_ h
  intro q sp d u tree part hs
  have f := hs.unfold
  refine ⟨f.sup, f.view, ?_, ?_⟩
  · intro ho
    apply f.old
    intro k v κ e
    cases k with
    | inl _ => rfl
    | inr a =>
      have ht := ho _ v κ e
      cases a <;> cases ht
  · intro k v κ C e hk
    cases k with
    | inl _ => cases hk
    | inr a =>
      cases a with
      | allocAt =>
        obtain rfl := Option.some.inj hk
        change Protocols.allocAtHolds (𝔸 := A) semR app v d u part
          (fun d₁ v₁ b p₁ => ASafe599 semR app q sp d₁ v₁ (κ b) p₁)
        apply allocation
        exact f.extra _ v κ (allocAtCl599 semR app) e rfl
      | cas => exact f.extra _ v κ C e hk
      | xchg => exact f.extra _ v κ C e hk
      | unshare => exact f.extra _ v κ C e hk

theorem triple {P : VAssn A Fam Fml} {B : X → VAssn A Fam Fml}
    (h : ATriple semR app D P c B) : Protocols.ATriple semR app D P c B := by
  intro names view part hd hv hp
  exact safe (h names view part hd hv hp)

end SSA.AtomicMigration.Proofs
