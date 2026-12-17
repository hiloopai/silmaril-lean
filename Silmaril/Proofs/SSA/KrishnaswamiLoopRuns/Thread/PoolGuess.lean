module

public import Silmaril.SSA.KrishnaswamiLoopRuns.Thread.PoolGuess.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolGuess.lean
   Revision 5681a2c5c2862dfde90b9e54086289850220bc8f.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-loop-runs.md. -/

public section

universe u

namespace SSA

namespace Sys

variable {St : Type*}

namespace AgreeM

variable {U V : Sys St} {Tk : St → Bool → St → Prop}

theorem proof_lr_reach_both (h : AgreeM U V Tk) {u u' : St} (hr : U.Reach u u') :
    V.Reach u u' ∨ ∃ w₁ b w₂, V.Reach u w₁ ∧ U.Reach u w₁ ∧ U.move w₁ b w₂ ∧ Tk w₁ b w₂ ∧
      U.Reach w₂ u' := by
  induction hr with
  | refl => exact Or.inl (Reach.refl u)
  | @tail u₁ u₂ h₁ ht ih =>
    rcases ih with hv | ⟨w₁, b, w₂, h1, h1', h2, h3, h4⟩
    · rcases ht with hs | ⟨b, hm⟩
      · exact Or.inl (hv.trans (Reach.step (h.step _ _ hs)))
      · rcases h.move _ _ _ hm with hm' | hk
        · exact Or.inl (hv.trans (Reach.move hm'))
        · exact Or.inr ⟨u₁, b, u₂, hv, h₁, hm, hk, Reach.refl _⟩
    · exact Or.inr ⟨w₁, b, w₂, h1, h1', h2, h3, h4.tail ht⟩

theorem proof_lr_inf_both (h : AgreeM U V Tk) {u : St} (hi : U.Inf u) :
    V.Inf u ∨ ∃ w₁ b w₂, V.Reach u w₁ ∧ U.Reach u w₁ ∧ U.move w₁ b w₂ ∧ Tk w₁ b w₂ ∧ U.Inf w₂ := by
  by_cases hex : ∃ w₁ b w₂, V.Reach u w₁ ∧ U.Reach u w₁ ∧ U.move w₁ b w₂ ∧ Tk w₁ b w₂ ∧ U.Inf w₂
  · exact Or.inr hex
  · refine Or.inl ⟨fun x => V.Reach u x ∧ U.Reach u x ∧ U.Inf x,
      ⟨Reach.refl u, Reach.refl u, hi⟩, ?_⟩
    rintro x ⟨hvx, hux, hix⟩
    obtain ⟨x₁, x₂, hr, hm, hi₂⟩ := hix.unfold
    rcases h.proof_lr_reach_both hr with hv | ⟨w₁, b, w₂, h1, h1', h2, h3, h4⟩
    · rcases h.move _ _ _ hm with hm' | hk
      · exact ⟨x₁, x₂, hv, hm', hvx.trans (hv.trans (Reach.move hm')),
          hux.trans (hr.trans (Reach.move hm)), hi₂⟩
      · exact (hex ⟨x₁, true, x₂, hvx.trans hv, hux.trans hr, hm, hk, hi₂⟩).elim
    · exact (hex ⟨w₁, b, w₂, hvx.trans h1, hux.trans h1', h2, h3,
        Inf.of_reach h4 (Inf.of_move hm hi₂)⟩).elim

end AgreeM

end Sys

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' X X' Y Z Z' : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 A']
  [Nominal 𝔸 X] [Nominal 𝔸 X'] [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Z'] {M : Machine 𝔸 S W}

section Take

variable {E : Env 𝔸 W Fml Y}

omit [Nominal 𝔸 A] [Nominal 𝔸 Y] in
theorem proof_lr_guess_sim_gone_runs {Rs : Y ⊕ A → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {d : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y}
    (hd : ∀ y r u, Rs (Sum.inl y) r u → u = d (Sum.inl y)) (F : E.Q → Prop)
    (ok : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q → Prop) :
    Sys.Sim
      (sys M sem ((E.guess M sem Rs F).gate ok) :
        Sys (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
          ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool)))
      (sys M sem ((E.resume M sem d F).gate ok))
      (fun u v => v = u ∧ NoOut M sem ((E.guess M sem Rs F).gate ok) u) :=
  (guess_agree (M := M) (sem := sem) hd F ok).sim_of_inv
    (I := fun u => NoOut M sem ((E.guess M sem Rs F).gate ok) u)
    (fun u u' hI hs => Sys.Always.step hI hs)
    (fun u b u' hI hm => Sys.Always.move hI hm)
    (fun u b u' hI hTk => by
      obtain ⟨s, a, r, _, _, ho, _⟩ := hTk
      rw [Sys.Always.here hI s] at ho
      cases ho)

end Take

end Pool

end SSA
