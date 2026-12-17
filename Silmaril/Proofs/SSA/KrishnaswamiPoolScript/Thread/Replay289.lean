module

public import Silmaril.SSA.KrishnaswamiPoolScript.Thread.PoolScript.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolScript.lean
   Revision 289d585a765bc1737371ed5ef57352dee26cf747. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V289d585a.SC.Pool.Proofs

open _root_.SSA.Pool _root_.SSA.SC.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
  [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

section Replay

variable {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : _root_.SSA.Pool.Env 𝔸 W Fml X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem Script.replay {G : Finset 𝔸} {H : Set (SHist 𝔸 W Fml X)}
    (hkn : ∀ q B N l acc q', E.move q B N l acc q' → B ⊆ N) {q₀ q : E.Q}
    {h : SHist 𝔸 W Fml X} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}
    (hg : Script.Gen E q₀ h q) {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hr : (sys M sem E).Reach (D, σ, q) u') :
    ∃ h', Script.Gen E q₀ h' u'.2.2 ∧ h.Pre h' ∧ ((∀ h₁ : SHist 𝔸 W Fml X, h₁.Pre h' → h₁ ∈ H) →
      (sys M sem (Env.script G H)).Reach (D, σ, h) (u'.1, u'.2.1, h')) := by
  induction hr with
  | refl => exact ⟨h, hg, SHist.Pre.refl h, fun _ => Sys.Reach.refl _⟩
  | @tail u₁ u₂ hr₁ ht ih =>
    obtain ⟨h₁, hg₁, hp₁, ih₁⟩ := ih
    have e : SHist.part h₁ = E.part u₁.2.2 := hg₁.part
    rcases ht with hs | ⟨acc, hm⟩
    · have hs' : EStep M sem E.part u₁ u₂ := hs
      cases hs' with
      | @mk D₁ σ₁ σ₂ q₁ t B N z hFit hstep hd =>
        refine ⟨h₁, hg₁, hp₁, fun hH => (ih₁ hH).tail (Or.inl ?_)⟩
        show EStep M sem SHist.part (D₁, σ₁, h₁) (_, σ₂, h₁)
        refine EStep.mk (z := z) (t := t) (B := B) (N := N) ?_ ?_ hd
        · rw [e]; exact hFit
        · show Step M sem σ₁ (SHist.part h₁) t B N σ₂
          rw [e]; exact hstep
    · have hm' : EMove sem E.part (fun q B N l q' => E.move q B N l acc q') u₁ u₂ := hm
      cases hm' with
      | @mk D₁ σ₁ σ₂ q₁ q₂ B N l z hFit hmv hmove hfit hd =>
        have hg₂ := Script.Gen.snoc hg₁ hmv
        have e' : SHist.part (h₁.snoc ⟨B, l, acc, E.part q₂⟩) = E.part q₂ := hg₂.part
        refine ⟨_, hg₂, hp₁.trans (SHist.pre_snoc _ _), fun hH =>
          (ih₁ fun h₂ hh₂ => hH h₂ (hh₂.trans (SHist.pre_snoc _ _))).tail (Or.inr ⟨acc, ?_⟩)⟩
        show EMove sem SHist.part (fun q B N l q' => Script.Mv G H q B N l acc q')
          (D₁, σ₁, h₁) (_, σ₂, h₁.snoc ⟨B, l, acc, E.part q₂⟩)
        refine EMove.mk (z := z) (B := B) (N := N) (l := l) ?_ ?_ ?_ ?_ hd
        · rw [e]; exact hFit
        · exact ⟨_, rfl, rfl, hkn _ _ _ _ _ _ hmv, rfl, rfl, 1, fun _ _ => rfl, _,
            hH _ (SHist.Pre.refl _), (one_smul _ _).symm⟩
        · rw [e, e']; exact hmove
        · rw [e']; exact hfit

end Replay

end SSA.V289d585a.SC.Pool.Proofs
