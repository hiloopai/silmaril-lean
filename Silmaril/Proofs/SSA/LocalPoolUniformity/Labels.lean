module

public import Silmaril.Proofs.SSA.LocalPoolUniformity.Denotation
import Silmaril.Proofs.SSA.LocalPoolUniformity.Rounds

/-! Validity of both sides and failure of the unrestricted pinned label rule. -/

public section

namespace SSA.LocalPoolUniformity.Labels.Proofs

open Nom SepAlg Ref
open scoped ProdAlg Pool.PoolTraces.Uniformity

private theorem asPost {A : lang.Ty} (γ : model.env []) (o : Obs) (D : Finset ℤ) :
    sumPost (Machine.namesPost (entries Unit) D) (Machine.namesPost (entries (model.ty A)) D) ⊆
      Machine.namesPost (postD (.prod K (counter A)) γ o) D := by
  rintro ⟨_ | _, p⟩ ⟨hi, hp⟩ <;> exact ⟨⟨∅, hi⟩, hp⟩

private theorem keyIn {D : Finset ℤ} {γ : model.env []} {e : model.lab key}
    (h : supp γ ∪ supp e ⊆ D) : (e : ℤ) ∈ D :=
  h (Finset.mem_union_right _ (by change (e : ℤ) ∈ supp (𝔸 := ℤ) (show ℤ from e); rw [supp_name]; simp))

theorem validErase : CValidLab K erase M := by
  intro γ x q hq D _ _
  exact Machine.safeD_ret (fun π _ => Tree.smul_ret π ()) ⟨∅, hq⟩

theorem validSource : CValidLab (.prod K M) source M := by
  intro γ x q hq D hD hp
  erw [sourceDen]
  have h := LocalPoolUniformity.Proofs.linkedSafe (m := .typed) (Q := Machine.namesPost (entries Unit))
    x (keyIn hD) ⟨hq, hp⟩
  exact h.conseq (fun D _ hx => (asPost (A := .base ()) γ q.2 D hx).1) (fun _ => subset_rfl)

theorem validTarget : CValidLab (.prod K K) target K := by
  intro γ x q hq D _ hp
  erw [targetDen]
  have h := LocalPoolUniformity.Proofs.rankedSafe (m := .typed) (Q := Machine.namesPost (entries Unit))
    x ⟨hq, hp⟩
  exact h.conseq (fun D _ hx => (asPost (A := .unit) γ q.2 D hx).1) (fun _ => subset_rfl)

private theorem squareModel (γ : model.env []) (o : Obs) (D : Finset ℤ) (x : ℤ) (p : Share)
    (hl : x ∈ D) (hm : (x, p) ∈ Machine.namesPost (entries ℤ) D) :
    PoolRel threads (Machine.namesPost (postD (.prod K K) γ o)) (fun _ => ∅) D
      (projected x) (ranked ()) p := by
  have hs := LocalPoolUniformity.Proofs.projectedSafe (m := .typed)
    (Q := Machine.namesPost (entries Unit)) x hl hm
  have ht := LocalPoolUniformity.Proofs.rankedSafe (m := .typed)
    (Q := Machine.namesPost (entries Unit)) () hm
  exact ⟨hs.conseq (asPost (A := .unit) γ o) (fun _ => subset_rfl),
    ht.conseq (asPost (A := .unit) γ o) (fun _ => subset_rfl), square .typed hl hm⟩

theorem roundEq : CEqLab equality (.prod K K) roundL roundR M := by
  intro γ x q hq D hD hp
  rw [roundLDen γ x, roundRDen γ x]
  exact squareModel γ q.2 D x q.1 (keyIn hD) ⟨hq, hp⟩

theorem validFeedbackR : CValidLab K feedbackR M := by
  intro γ e q hq D hD hp
  unfold feedbackR
  rw [CTm.den_ssubst]
  exact CValidLab.slet equivariant w1
    (CValidLab.fix equivariant w1 (CValidLab.stoup K) validTarget) validErase γ e q hq D hD hp

private theorem suppUnit : supp (𝔸 := ℤ) () = ∅ :=
  Finset.subset_empty.1 (supp_subset fun _ _ => rfl)

theorem losesName : ¬ erase.KeepsNames M := by
  intro h
  have he := h () (0 : ℤ) () (initial, Obs.none) ⟨0, rfl⟩ rfl
  change supp (𝔸 := ℤ) (0 : ℤ) ⊆ supp () ∪ supp () ∪ supp initial at he
  simp [supp_name, suppUnit, suppInitial] at he

theorem feedbackNe : ¬ CEqLab equality K feedbackL feedbackR M := by
  intro h
  have hd : supp (𝔸 := ℤ) () ∪ supp (0 : ℤ) ⊆ {0} := by simp [supp_name, suppUnit]
  have he := h () (0 : ℤ) (initial, Obs.none) ⟨0, rfl⟩ {0} hd initialEntry.2
  erw [feedbackLDen, feedbackRDen] at he
  exact notLe .typed he.2.2.1

end SSA.LocalPoolUniformity.Labels.Proofs
