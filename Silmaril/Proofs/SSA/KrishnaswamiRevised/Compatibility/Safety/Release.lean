module

public import Silmaril.SSA.KrishnaswamiRevised.Compatibility.Safety.Defs
import Silmaril.SSA.Krishnaswami.Thread.SafeDTotLaws.Thms

/-! Proofs of Silmaril's strictness examples for Krishnaswami's two release clauses. -/

public section

universe u

namespace SSA.Machine.Proofs.Safety

open Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {Fml : Type u} [Nominal 𝔸 Fml] (X : Type u) [Nominal 𝔸 X]

/-- The empty part and the held cell are distinct subparts of the cell. -/
private theorem imprecise (ℓ : 𝔸) (φ : Fml) :
    ¬ Precise (fun _ => (Set.univ : Set (Part 𝔸 W Fml))) φ := by
  intro h
  let cl := LCell.full true φ
  let p := cell W ℓ cl
  have he := h p p emp (Set.mem_univ _) (Set.mem_univ _) (Sub.of_join_left (join_emp p))
    (Sub.of_join_right (join_emp p))
  have e := congrArg (fun y => y.2.2.1.val ℓ) he
  rw [show p.2.2.1.val ℓ = some cl from FMap.val_single_self ℓ cl] at e
  cases e

omit [Infinite 𝔸] in
private theorem support_release (ℓ : 𝔸) {D : Finset 𝔸} (hℓ : ℓ ∈ D) :
    Supports (↑D : Set 𝔸) (releaseThenStop Fml S X ℓ) := by
  apply Tree.supports_node_const _ (stopTree_supports _)
  intro π hπ
  exact ActSig.Act.ext rfl (heq_of_eq (hπ ℓ hℓ))

theorem releaseSafety (ℓ : 𝔸) (φ : Fml) (lvl : Fml → ℕ) :
    let p := cell W ℓ (LCell.full true φ)
    let D := supp (𝔸 := 𝔸) p
    let c := releaseThenStop Fml S X ℓ
    let sem := fun _ => Set.univ
    M.SafeD sem (fun _ => ∅) (fun _ => Set.univ) D c p ∧
      ¬ M.SafeDRev sem (fun _ => ∅) (fun _ => Set.univ) D c p ∧
      M.SafeDTot True sem lvl (fun _ _ => ∅) (fun _ _ => Set.univ) D c p ⊤ {lvl φ} ∧
      ¬ M.SafeDTotRev True sem lvl (fun _ _ => ∅) (fun _ _ => Set.univ) D c p ⊤ {lvl φ} := by
  let cl := LCell.full true φ
  have hℓ : ℓ ∈ supp (𝔸 := 𝔸) (cell W ℓ cl) := by
    rw [supp_cell]
    exact Finset.mem_insert_self _ _
  have hs := support_release (Fml := Fml) (S := S) X ℓ hℓ
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact safeD_release hs (cl := cl) rfl (join_comm (join_emp _))
      (Set.mem_univ _) (join_emp emp) fun _ _ =>
        safeD_stop (stopTree_supports _) (Set.mem_univ _)
  · intro h
    obtain ⟨cl', _, _, _, _, hpr, _⟩ := h.unfold.release ℓ _ rfl
    exact imprecise (W := W) ℓ cl'.fml hpr
  · exact safeDTot_release hs (cl := cl) rfl (join_comm (join_emp _))
      (Set.mem_univ _) (join_emp emp) (fun _ => noHeld_emp) fun _ _ =>
        safeDTot_stop (stopTree_supports _) (Set.mem_univ _)
  · intro h
    obtain ⟨cl', _, _, _, _, hpr, _⟩ := h.unfold.release ℓ _ rfl
    exact imprecise (W := W) ℓ cl'.fml hpr

theorem releaseTEq (hW : NomSepAlg.W1 𝔸 W) (ℓ : 𝔸) (φ : Fml) :
    let p := cell W ℓ (LCell.full true φ)
    let D := supp (𝔸 := 𝔸) p
    let c := releaseThenStop Fml S X ℓ
    let sem := fun _ => Set.univ
    M.TEq sem (fun _ => ∅) (fun _ => Set.univ) D c c p ∧
      ¬ M.TEqRev sem (fun _ => ∅) (fun _ => Set.univ) D c c p := by
  obtain ⟨hs, hn, _⟩ := releaseSafety M X ℓ φ (fun _ => 0)
  refine ⟨TEq.thr subset_rfl hs hs ?_, fun h => hn h.unfold.safe⟩
  intro G hG r m G' p' hg
  obtain ⟨cl, p₀, pR, p₁, -, hj, -, hj₁, hj', rfl, he⟩ := hg
  subst G'
  apply teq_stop _ (Set.mem_univ _)
  have hw : NomSepAlg.W1 𝔸 (Part 𝔸 W Fml) := part_W1 hW
  have hsub : supp p₀ ∪ supp (cell W ℓ cl) ⊆ G := by
    rw [← hw _ _ _ hj]
    exact hG
  rw [hw _ _ _ hj₁] at hsub
  rw [hw _ _ _ hj', supp_cell]
  rw [supp_cell] at hsub
  exact Finset.union_subset (Finset.subset_union_right.trans (Finset.subset_union_left.trans hsub))
    (Finset.subset_union_right.trans hsub)

end SSA.Machine.Proofs.Safety
