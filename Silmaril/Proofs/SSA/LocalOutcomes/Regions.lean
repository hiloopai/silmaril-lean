module

public import Silmaril.SSA.LocalOutcomes.Independence.Thms
public import Silmaril.SSA.LocalOutcomes.Typing.Thms

/- New proofs for Neel Krishnaswami’s ssa-v2, §§6.4–6.5 of lab-assertions-theory.md.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.LocalOutcomes

open Nom SepAlg Machine Ref
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {𝓔 : EffAlg I} {Γ : Ctx S} {l k k' : S.LTy}

private theorem den_order {A B : S.Ty} (c₁ : RTm I Γ (.arr A) .reg) (c₂ : RTm I Γ (.arr B) .reg)
    (r : RTm I (B :: A :: Γ) l .reg) (γ : I.env Γ) :
    (RTm.slet (.lam (.slet (.lam r) c₂.wk)) c₁).den γ =
      ((c₁.den γ).bind fun x => (c₂.den γ).bind fun y => r.den ((γ, x), y)) := by
  simp only [RTm.den, RTm.den_wk]

omit [Infinite 𝔸] in
private theorem supports_frame {X : Type} [Nominal 𝔸 X] {Q : Set (X × W)} {F : Set W}
    {s t : Finset 𝔸} (hq : Supports (↑s : Set 𝔸) Q) (hf : Supports (↑t : Set 𝔸) F) :
    Supports (↑(s ∪ t) : Set 𝔸) (starPost Q F) := by
  rw [Finset.coe_union]
  exact supports_starPost hq hf

/-- Semantic M8. It suffices to give triples, locality and possible outcomes
on the two owned parts. The third region only needs a triple. -/
theorem Proofs.eqReg_of_local (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W)
    {L : LTyR I Γ l} {A B : S.Ty} {Q₁ : Assn I (A :: Γ)} {Q₂ : Assn I (B :: Γ)}
    {P₁ P₂ F : Assn I Γ} {r₁ : RTm I Γ (.arr A) .reg} {r₂ : RTm I Γ (.arr B) .reg}
    {r : RTm I (B :: A :: Γ) l .reg} {φ₁ φ₂ : Fx}
    (h₁ : TypReg (.arr A Q₁ φ₁) r₁ P₁) (h₂ : TypReg (.arr B Q₂ φ₂) r₂ P₂)
    (h : TypReg L.wk.wk r ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk))
    (hL₁ : Region r₁ P₁) (hL₂ : Region r₂ P₂)
    (n₁ : ∀ γ p, p ∈ P₁.sat γ → I.M.Diverges (r₁.den γ) p ∨ ∃ o, I.M.ExitsTo (r₁.den γ) p o)
    (n₂ : ∀ γ p, p ∈ P₂.sat γ → I.M.Diverges (r₂.den γ) p ∨ ∃ o, I.M.ExitsTo (r₂.den γ) p o) :
    EqReg L (.slet (.lam (.slet (.lam r) r₂.wk)) r₁)
      (.slet (.lam (.slet (.lam (r.ren Ren.swap)) r₁.wk)) r₂) ((P₁.star P₂).star F) := by
  have hM := withGhost_equivariant (El := TyDen I.base) hE
  have hN := withGhost_noInvent (El := TyDen I.base) hI hW1
  have ha : AgreeReg (.slet (.lam (.slet (.lam r) r₂.wk)) r₁)
      (.slet (.lam (.slet (.lam (r.ren Ren.swap)) r₁.wk)) r₂) ((P₁.star P₂).star F) := by
    intro γ
    rw [den_order, den_order]
    have sw : (fun y => (r₁.den γ).bind fun x => (r.ren Ren.swap).den ((γ, y), x)) =
        (fun y : I.lab (.arr B) => (r₁.den γ).bind fun x => r.den ((γ, x), y)) := by
      funext y
      congr 1
      funext x
      exact RTm.den_swap r γ x y
    rw [sw]
    exact (commute hM hN hW1 (r₁.supports_den γ) (r₂.supports_den γ)
      (r := fun x y => r.den ((γ, x), y))
      (funSupports_cont₂ r γ id id (fun _ _ => rfl) (fun _ _ => rfl))
      (hL₁ γ) (hL₂ γ) (n₁ γ) (n₂ γ)).frame (F.sat γ)
  have hl : TypReg L (.slet (.lam (.slet (.lam r) r₂.wk)) r₁) ((P₁.star P₂).star F) := by
    intro γ
    rw [den_order]
    have s₁ := (LTyR.arr A Q₁ φ₁).supports_post γ
    have s₂ := (LTyR.arr B Q₂ φ₂).supports_post γ
    have sF := F.supports γ
    have sR := L.supports_post γ
    have s₁' := supports_frame s₁ (P₂.supports γ)
    have ht₁ := Triple.frame s₁' sF (Triple.frame s₁ (P₂.supports γ) (h₁ γ))
    refine Triple.bind hM (r₁.supports_den γ) (supports_frame s₁' sF) sR ht₁ fun x => ?_
    have sx := Q₁.supports (γ, x)
    have s₂' := supports_frame s₂ sx
    have ht₂ := Triple.frame s₂' sF (Triple.frame s₂ sx (h₂ γ))
    refine Triple.bind hM (r₂.supports_den γ) (supports_frame s₂' sF) sR ?_ fun y => ?_
    · rintro w ⟨u, f, ⟨p, q, hp, hq, j⟩, hf, l⟩
      exact ht₂ w ⟨u, f, ⟨q, p, hq, hp, join_comm j⟩, hf, l⟩
    · have hr := h ((γ, x), y)
      rw [LTyR.post_wk, LTyR.post_wk] at hr
      rintro w ⟨u, f, ⟨q, p, hq, hp, j⟩, hf, l⟩
      exact hr w (par_post_sub (φ₁ := φ₁) (φ₂ := φ₂) γ (x, y)
        ⟨u, f, ⟨p, q, join_comm j, hp, hq⟩, hf, l⟩)
  exact ⟨validReg_none_iff.mpr hl,
    validReg_none_iff.mpr (fun γ => (hl γ).of_agree (ha γ)), ha⟩

/-- Theory §§6.5 and 8.2. Both typings and divergence-sensitive agreement
follow from the three derivations. Only the two prefix effects require
`nb`. No pairwise action independence, termination or determinism is assumed. -/
theorem Proofs.m8
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Δ : Ctx S} {z : S.LTy} (L : LTyR I Δ z) (r r' : RTm I Δ z .reg) (P : Assn I Δ),
      Sg.ax L r r' P → EqReg L r r' P)
    (h9 : I9 Sg)
    {L : LTyR I Γ l} {A B : S.Ty} {Q₁ : Assn I (A :: Γ)} {Q₂ : Assn I (B :: Γ)}
    {P₁ P₂ F : Assn I Γ} {r₁ : RTm I Γ (.arr A) .reg} {r₂ : RTm I Γ (.arr B) .reg}
    {r : RTm I (B :: A :: Γ) l .reg} {m₁ m₂ m : Mode} {φ₁ φ₂ : Fx}
    {ε₁ ε₂ : 𝓔.E Γ} {ε : 𝓔.E (B :: A :: Γ)}
    (d₁ : Der Sg 𝓔 (.reg m₁ (.arr A Q₁ φ₁) r₁ P₁ ε₁))
    (d₂ : Der Sg 𝓔 (.reg m₂ (.arr B Q₂ φ₂) r₂ P₂ ε₂))
    (d : Der Sg 𝓔 (.reg m L.wk.wk r ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk) ε))
    (hn₁ : 𝓔.pred .nb ε₁) (hn₂ : 𝓔.pred .nb ε₂) :
    EqReg L (.slet (.lam (.slet (.lam r) r₂.wk)) r₁)
      (.slet (.lam (.slet (.lam (r.ren Ren.swap)) r₁.wk)) r₂) ((P₁.star P₂).star F) := by
  have h₁ := Der.sound hE hI hW1 hW2 hSg hAx d₁
  have h₂ := Der.sound hE hI hW1 hW2 hSg hAx d₂
  have h := Der.sound hE hI hW1 hW2 hSg hAx d
  exact Proofs.eqReg_of_local hE hI hW1 (ValidReg.typ h₁) (ValidReg.typ h₂) (ValidReg.typ h)
    (region hE hI hW1 hW2 hSg hAx h9 d₁ hn₁) (region hE hI hW1 hW2 hSg hAx h9 d₂ hn₂)
    (fun γ p hp => (((h₁ γ).2 .nb hn₁).1 p hp _ _ (join_emp p)).2.1)
    (fun γ p hp => (((h₂ γ).2 .nb hn₂).1 p hp _ _ (join_emp p)).2.1)

end SSA.LocalOutcomes
