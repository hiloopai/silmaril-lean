module

public import Silmaril.Proofs.SSA.Refinement.Uniform.Denotation
import Silmaril.Proofs.SSA.Refinement.Uniform.Comparison

/-!
# Validity of the label premises and failure of the conclusion

Extends Silmaril’s `LocalPoolUniformity.Labels` to designated syntax with a silent loop.

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.Uniform

open Nom Pool SepAlg
open PoolTraces.Uniformity (Rank Ledger Credit permits extendsMap)
open scoped Pointwise ProdAlg PoolTraces.Uniformity

namespace Labels

open _root_.SSA.Ref _root_.SSA.Designated.SC _root_.SSA.Designated.Ref

namespace Proofs

private theorem asPost {A : language.Ty} (γ : model.toInterpretation.env []) (o : Obs) (D : Finset ℤ) :
    sumPost (Machine.namesPost (entries Unit) D) (Machine.namesPost (entries (model.toInterpretation.ty A)) D) ⊆
      Machine.namesPost (postD (.prod K (counter A)) γ o) D := by
  rintro ⟨_ | _, p⟩ ⟨hi, hp⟩ <;> exact ⟨⟨∅, hi⟩, hp⟩

private theorem keyIn {D : Finset ℤ} {γ : model.toInterpretation.env []} {e : model.toInterpretation.lab key}
    (h : supp γ ∪ supp e ⊆ D) : (e : ℤ) ∈ D :=
  h (Finset.mem_union_right _ (by change (e : ℤ) ∈ supp (𝔸 := ℤ) (show ℤ from e); rw [supp_name]; simp))

theorem validErase : CValidLab K erase M := by
  intro γ x q hq D _ _
  exact Machine.safeD_retRev (fun π _ => Tree.smul_ret π ()) ⟨∅, hq⟩

theorem validSource : CValidLab (.prod K M) source M := by
  intro γ x q hq D hD hp
  erw [sourceDen]
  have h := Uniform.Proofs.safeLinked (Q := Machine.namesPost (entries Unit))
    (keyIn hD) ⟨hq, hp⟩
  exact h.conseq (fun D _ hx => (asPost (A := .base ()) γ q.2 D hx).1) (fun _ => subset_rfl)

theorem validTarget : CValidLab (.prod K K) target K := by
  intro γ x q hq D _ hp
  erw [targetDen]
  have h := Uniform.Proofs.safeRanked (Q := Machine.namesPost (entries Unit))
    ⟨hq, hp⟩
  exact h.conseq (fun D _ hx => (asPost (A := .unit) γ q.2 D hx).1) (fun _ => subset_rfl)

private theorem squareModel (γ : model.toInterpretation.env []) (o : Obs) (D : Finset ℤ) (x : ℤ) (p : Share)
    (hl : x ∈ D) (hm : (x, p) ∈ Machine.namesPost (entries ℤ) D) :
    PoolRel thr (Machine.namesPost (postD (.prod K K) γ o)) (fun _ => ∅) D
      (projected x) (ranked ()) p := by
  have hs := Uniform.Proofs.safeProjected
    (Q := Machine.namesPost (entries Unit)) hl hm
  have ht := Uniform.Proofs.safeRanked
    (Q := Machine.namesPost (entries Unit)) hm
  exact ⟨hs.conseq (asPost (A := .unit) γ o) (fun _ => subset_rfl),
    ht.conseq (asPost (A := .unit) γ o) (fun _ => subset_rfl), (square hl hm).1⟩

theorem roundEq : CEqLab equality (.prod K K) roundL roundR M := by
  intro γ x q hq D hD hp
  rw [roundLDen γ x, roundRDen γ x]
  exact squareModel γ q.2 D x q.1 (keyIn hD) ⟨hq, hp⟩

theorem validExit : CValidLab K exit K := by
  intro γ x q hq D _ _
  exact Machine.safeD_retRev (fun π _ => Tree.smul_ret π ()) ⟨∅, hq⟩

theorem validFeedbackL : CValidLab K feedbackL M := by
  intro γ x q hq D hx hp
  erw [feedbackLDen]
  exact Machine.SafeDRev.dagger Uniform.Proofs.linkedSupp
    (fun _ _ _ _ hr he => Uniform.Proofs.safeLinked (Uniform.Proofs.keyKnown hr) he)
    (Finset.empty_subset D) (Uniform.Proofs.supportsKey (keyIn hx)) ⟨hq, hp⟩

theorem validFeedbackR : CValidLab K feedbackR M := by
  intro γ x q hq D _ hp
  erw [feedbackRDen]
  exact Machine.SafeDRev.dagger Uniform.Proofs.rankedSupp
    (fun _ _ _ _ _ he => Uniform.Proofs.safeRanked he)
    (Finset.empty_subset D) (fun π _ => Tree.smul_ret π ()) ⟨hq, hp⟩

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
  exact notLe he.2.2.1

theorem roundRuns (γ : model.toInterpretation.env []) (x : ℤ) (q : LPart ℤ World Formula)
    (D : Finset ℤ) (hq : q ∈ M.at γ x) (hx : supp γ ∪ supp x ⊆ D) (hp : supp q.1 ⊆ D) :
    Pool.EquivRet machine sem D (roundL.den γ x) (roundR.den γ x) q.1 := by
  erw [roundLDen, roundRDen]
  exact squareRuns (keyIn hx) ⟨hq, hp⟩

theorem feedbackNotLeRet :
    ¬ Pool.LeRet machine sem {0} (feedbackL.den () 0) (feedbackR.den () 0) initial := by
  erw [feedbackLDen, feedbackRDen]
  exact notLeRet

end Proofs

end Labels

end SSA.Refinement.Uniform
