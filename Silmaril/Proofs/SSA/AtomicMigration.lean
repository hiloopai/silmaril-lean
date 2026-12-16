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
  {s : Finset A} {P : VAssn A Fam Fml} {B : X → VAssn A Fam Fml}

theorem at_input
    (hsem : ∀ (π : FinPerm A) f u z, z ∈ semR f u → π • z ∈ semR (π • f) (π • u))
    (happ : ∀ (π : FinPerm A) q v, app (π • q) (π • v) = π • app q v)
    (h : ATriple semR app s P c B)
    (hb : Supports (↑D : Set A) (Atomic.retPost B ∅)) (hc : Supports (↑D : Set A) c)
    (hv : supp (𝔸 := A) V ⊆ D) (hp : supp p ⊆ D) (hP : p ∈ P V) :
    Protocols.ASafe semR app (namesPostR (Atomic.retPost B ∅)) (fun _ => ∅) D V c p := by
  have h₁ := Protocols.ATriple.of_fixed h (D ∪ s) V p Finset.subset_union_right
    (hv.trans Finset.subset_union_left) hP
  have he : Supports (↑D : Set A) (∅ : Set (RA.View A × APart A Fam Fml)) :=
    fun π _ => by simp
  have h₂ := Protocols.ASafe.forget_names hsem happ hb he hc hv hp h₁
  exact h₂.conseq (fun _ => subset_rfl) (fun _ _ hz => hz.1)

theorem rebase
    (hsem : ∀ (π : FinPerm A) f u z, z ∈ semR f u → π • z ∈ semR (π • f) (π • u))
    (happ : ∀ (π : FinPerm A) q v, app (π • q) (π • v) = π • app q v)
    (h : ATriple semR app s P c B)
    (hb : Supports (↑D : Set A) (Atomic.retPost B ∅)) (hc : Supports (↑D : Set A) c)
    (hp : ∀ u z, z ∈ P u → supp z ⊆ D ∪ supp (𝔸 := A) u) :
    Protocols.ATriple semR app D P c B := by
  intro d u z hd hu hz
  have hs := at_input hsem happ h (supports_mono hd hb) (supports_mono hd hc) hu
    ((hp u z hz).trans (Finset.union_subset hd hu)) hz
  exact hs.conseq (fun _ _ hy => hy.1) (fun _ => subset_rfl)

theorem new_triple (s : Finset A) :
    Protocols.ATriple meaning family s (fun _ => {emp}) (allocate A)
      (fun _ _ => Set.univ) := by
  obtain ⟨a, _⟩ := Infinite.exists_notMem_finset s
  have h := (old_triple_iff {a}).mpr (Finset.singleton_nonempty a)
  refine rebase (fun π _ _ _ hp => meaning_smul π hp) family_smul h ?_ ?_ ?_
  · change Supports (↑s : Set A) (Set.univ : Set (A × RA.View A × APart A A A))
    exact fun π _ => by simp
  · exact supports_opA (k := .inr .allocAt) (v := .num 0)
      ((Val.supp_num (𝔸 := A) 0).le.trans (Finset.empty_subset s))
  · intro u z hz
    have he : z = emp := hz
    rw [he, supp_emp]
    exact Finset.empty_subset _

end SSA.AtomicMigration.Proofs
