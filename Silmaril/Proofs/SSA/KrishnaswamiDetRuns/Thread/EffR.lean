module

public import Silmaril.SSA.KrishnaswamiDetRuns.Thread.EffR.Defs

/- Neel Krishnaswami, ssa-v2, lean/SSA/SC/Thread/EffR.lean
   Revision 4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1.
   See NOTICES/KrishnaswamiSSA and docs/ssa/ssa-v2/krishnaswami-det-runs-thread.md. -/

public section

universe u

namespace SSA.V4b3f8f5b.SC.Pool

open Nom SepAlg
open _root_.SSA.Pool hiding DetR UnitR
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D D' : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem RoR.proof_detR (h : RoR M sem D c p) : DetR M sem D c p := by
  rcases h with ⟨e, he⟩ | h0
  · refine .thr (D₁ := D ∪ supp e) (Tree.ret e) Finset.subset_union_left
      (Machine.supports_ret_of_supp Finset.subset_union_right) (Machine.psiDet_ret D e p.1) ?_
    rw [Tree.thrF_ret]
    exact he.mono Finset.subset_union_left
  · refine .thr (D₁ := D) ⊥ subset_rfl (fun π _ => Tree.smul_bot π) ?_ ?_
    · rintro h rfl g w -
      exact ⟨M.not_faults_bot, Or.inl ⟨M.diverges_bot, fun o ⟨B, x, w', hx, _⟩ =>
        M.not_exits_bot hx⟩⟩
    · rw [Tree.thrF_bot]
      exact h0

theorem DetR.proof_of_le (h : LeRet M sem D c' c p) (hd : DetR M sem D c p) : DetR M sem D c' p := by
  cases hd with
  | thr c₀ hD hs hdet hle => exact .thr c₀ hD hs hdet ((h.mono hD).trans hle)
  | seq u κ Mid hD hκ hsd hv hu hk hle =>
    exact .seq u κ Mid hD hκ hsd hv hu hk ((h.mono hD).trans hle)
  | loop b J a hD hJ hb hsd hv hd ha hm hle =>
    exact .loop b J a hD hJ hb hsd hv hd ha hm ((h.mono hD).trans hle)

theorem DetR.proof_mono (h : DetR M sem D c p) (hD : D ⊆ D') : DetR M sem D' c p := by
  induction h generalizing D' with
  | @thr _ _ _ D₁ _ _ c₀ _ hs hdet hle =>
    exact .thr (D₁ := D₁ ∪ D') c₀ Finset.subset_union_right
      (hs.mono (Finset.coe_subset.2 Finset.subset_union_left)) hdet
      (hle.mono Finset.subset_union_left)
  | @seq _ _ _ _ _ D₁ _ _ _ u κ Mid _ hκ hsd hv _ hk hle ihu _ =>
    exact .seq (D₁ := D₁ ∪ D') u κ Mid Finset.subset_union_right hκ
      (hsd.trans Finset.subset_union_left) (hv.mono Finset.subset_union_left)
      (ihu Finset.subset_union_left)
      (fun D'' z r hDD hz hr hm => hk D'' z r (Finset.subset_union_left.trans hDD) hz hr hm)
      (hle.mono Finset.subset_union_left)
  | @loop _ _ _ _ _ D₁ _ _ _ b J a _ hJ hb hsd hv hd ha hm hle _ =>
    exact .loop (D₁ := D₁ ∪ D') b J a Finset.subset_union_right hJ hb
      (hsd.trans Finset.subset_union_left) hv hd
      (ha.mono (Finset.coe_subset.2 Finset.subset_union_left))
      (hJ _ _ Finset.subset_union_left hm) (hle.mono Finset.subset_union_left)

theorem DetR.proof_anti (h : DetR M sem D' c p) (hD : D ⊆ D') : DetR M sem D c p := by
  cases h with
  | thr c₀ hD' hs hdet hle => exact .thr c₀ (hD.trans hD') hs hdet hle
  | seq u κ Mid hD' hκ hsd hv hu hk hle => exact .seq u κ Mid (hD.trans hD') hκ hsd hv hu hk hle
  | loop b J a hD' hJ hb hsd hv hd ha hm hle =>
    exact .loop b J a (hD.trans hD') hJ hb hsd hv hd ha hm hle

theorem UnitR.proof_of_le {π : Pred} (h : LeRet M sem D c' c p) (hu : UnitR M sem π D c p) :
    UnitR M sem π D c' p := by
  cases π
  · exact RoR.of_le h hu
  · exact DetR.proof_of_le h hu
  · exact NbR.of_leR h hu

theorem UnitR.proof_mono {π : Pred} (h : UnitR M sem π D c p) (hD : D ⊆ D') : UnitR M sem π D' c p := by
  cases π
  · exact RoR.mono h hD
  · exact DetR.proof_mono h hD
  · exact NbR.mono h hD

theorem UnitR.proof_of_ro (h : RoR M sem D c p) (π : Pred) : UnitR M sem π D c p := by
  cases π
  · exact h
  · exact RoR.proof_detR h
  · exact h.nbR

end SSA.V4b3f8f5b.SC.Pool
