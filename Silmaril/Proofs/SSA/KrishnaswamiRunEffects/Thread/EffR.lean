module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffR.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/EffR.lean
   Revision 4b7f6b5085ac930ff26a10957c82338f8e0799eb. See docs/ssa/ssa-v2/krishnaswami-run-effects.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D D' : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

section Stuck

variable {E : Env 𝔸 W Fml X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_not_stuckAt_ret' {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {x : X} {p : Part 𝔸 W Fml}
    {o : Option Fml} {q q' : E.Q}
    (hF : Fits sem (Cfg.one T t (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) p o) (E.part q)) :
    ¬ StuckAt M sem E D (Cfg.one T t (Tree.ret x) p o) q q' := by
  rintro ⟨D', σ', hr, hne, hdead⟩
  obtain ⟨⟨z, hz⟩, h0 | h1⟩ := reach_ret (t := t) (x := x) (p := p) hr hF (Or.inr rfl)
  · exact hne h0
  · dsimp only at h1
    have hst : Step M sem σ' (E.part q') t ∅ ∅ ((σ'.dropThr t).putOut t x p) :=
      Step.ret (by rw [h1]; exact FMap.val_single_self _ _)
    exact hdead.2 _ (Or.inl (EStep.mk hz hst (Finset.disjoint_empty_left _)))

end Stuck

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem proof_nbR_iff : NbR M sem Sp D c p ↔
    ∀ (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D₁ : Finset 𝔸) (q : E.Q) (t : 𝔸)
      (T : Tbl 𝔸 W Fml) (o : Option Fml), D ⊆ D₁ → Start E D₁ T t p o q → StopOk sem Sp o →
      Fits sem (Cfg.one T t c p o) (E.part q) → ∀ q',
        ¬ StuckAt M sem E D₁ (Cfg.one T t c p o) q q' :=
  ⟨fun h E _ D₁ q t T o hD hK hS hF q' hs => not_stuckAt_bot (h E D₁ q t T o hD hK hS hF q' hs),
    fun h E _ D₁ q t T o hD hK hS hF q' hs => (h E D₁ q t T o hD hK hS hF q' hs).elim⟩

namespace NbR

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem proof_ret (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸) (x : X) (p : Part 𝔸 W Fml) :
    NbR M sem Sp D (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) p :=
  proof_nbR_iff.2 fun _ _ _ _ _ _ _ _ _ _ hF _ => proof_not_stuckAt_ret' hF

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem proof_of_le (h : ShowsStuckS M sem Sp D c' c p) (hn : NbR M sem Sp D c p) :
    NbR M sem Sp D c' p :=
  ShowsStuckS.trans h hn

theorem proof_of_leR (h : LeR M sem Sp D c' c p) (hn : NbR M sem Sp D c p) : NbR M sem Sp D c' p :=
  proof_of_le h.stuck hn

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem proof_mono (h : NbR M sem Sp D c p) (hD : D ⊆ D') : NbR M sem Sp D' c p :=
  ShowsStuckS.mono h hD

end NbR

namespace RoR

theorem proof_of_le (h : LeRet M sem D c' c p) (hr : RoR M sem D c p) : RoR M sem D c' p := by
  rcases hr with ⟨e, he⟩ | h0
  · exact Or.inl ⟨e, h.trans he⟩
  · exact Or.inr (h.trans h0)

theorem proof_mono (h : RoR M sem D c p) (hD : D ⊆ D') : RoR M sem D' c p := by
  rcases h with ⟨e, he⟩ | h0
  · exact Or.inl ⟨e, he.mono hD⟩
  · exact Or.inr (h0.mono hD)

theorem proof_nbR (h : RoR M sem D c p) : NbR M sem (fun _ => ∅) D c p := by
  rcases h with ⟨e, he⟩ | h0
  · exact NbR.proof_of_leR he (NbR.proof_ret _ D e p)
  · exact h0.stuck

theorem proof_detR (h : RoR M sem D c p) : DetR M sem D c p := by
  rcases h with ⟨e, he⟩ | h0
  · refine ⟨supp e, Tree.ret e, Machine.ret_supported Finset.subset_union_right,
      Machine.psiDet_ret D e p.1, ?_⟩
    rw [Tree.thrF_ret]
    exact he.mono Finset.subset_union_left
  · refine ⟨∅, ⊥, fun π _ => Tree.smul_bot π, ?_, ?_⟩
    · rintro h rfl g w -
      exact ⟨M.not_faults_bot, Or.inl ⟨M.diverges_bot, fun o ⟨B, x, w', hx, _⟩ =>
        M.not_exits_bot hx⟩⟩
    · rw [Tree.thrF_bot]
      exact h0.mono Finset.subset_union_left

end RoR

namespace DetR

theorem proof_of_le (h : LeRet M sem D c' c p) (hd : DetR M sem D c p) : DetR M sem D c' p := by
  obtain ⟨s, c₀, hs, hdet, hle⟩ := hd
  exact ⟨s, c₀, hs, hdet, (h.mono Finset.subset_union_left).trans hle⟩

theorem proof_mono (h : DetR M sem D c p) (hD : D ⊆ D') : DetR M sem D' c p := by
  obtain ⟨s, c₀, hs, hdet, hle⟩ := h
  have hsub : D ∪ s ⊆ D' ∪ s := Finset.union_subset_union_left hD
  exact ⟨s, c₀, hs.mono (Finset.coe_subset.2 hsub), hdet, hle.mono hsub⟩

end DetR

namespace UnitR

theorem proof_of_le {π : Pred} (h : LeRet M sem D c' c p) (hu : UnitR M sem π D c p) :
    UnitR M sem π D c' p := by
  cases π
  · exact RoR.proof_of_le h hu
  · exact DetR.proof_of_le h hu
  · exact NbR.proof_of_leR h hu

theorem proof_mono {π : Pred} (h : UnitR M sem π D c p) (hD : D ⊆ D') : UnitR M sem π D' c p := by
  cases π
  · exact RoR.proof_mono h hD
  · exact DetR.proof_mono h hD
  · exact NbR.proof_mono h hD

theorem proof_of_ro (h : RoR M sem D c p) (π : Pred) : UnitR M sem π D c p := by
  cases π
  · exact h
  · exact h.proof_detR
  · exact h.proof_nbR

end UnitR

end Pool

end SSA
