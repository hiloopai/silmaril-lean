module

public import Silmaril.Proofs.SSA.FiniteExchange.Separate
public import Silmaril.SSA.Krishnaswami.Ref.Sound.Thms

/-! Region interface for Neel Krishnaswami's sequential M8.
The typing and renaming argument follows Silmaril's LocalOutcomes.Regions. -/

@[expose] public section
namespace SSA.FiniteExchange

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

theorem Proofs.eqReg (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W)
    {L : LTyR I Γ l} {A B : S.Ty} {Q₁ : Assn I (A :: Γ)} {Q₂ : Assn I (B :: Γ)}
    {P₁ P₂ F : Assn I Γ} {r₁ : RTm I Γ (.arr A) .reg} {r₂ : RTm I Γ (.arr B) .reg}
    {r : RTm I (B :: A :: Γ) l .reg} {φ₁ φ₂ : Fx}
    (h₁ : TypReg (.arr A Q₁ φ₁) r₁ P₁) (h₂ : TypReg (.arr B Q₂ φ₂) r₂ P₂)
    (h : TypReg L.wk.wk r ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk))
    (hs : ∀ γ, Separated I.M (r₁.den γ) (r₂.den γ) (P₁.sat γ) (P₂.sat γ))
    (hb : ∀ γ, (I.M.TripleTotal (r₁.den γ) (P₁.sat γ) ((LTyR.arr A Q₁ φ₁).post γ) ∧
                 I.M.TripleTotal (r₂.den γ) (P₂.sat γ) ((LTyR.arr B Q₂ φ₂).post γ)) ∨
               (FiniteOn I.M (r₁.den γ) (P₁.sat γ) ∧ FiniteOn I.M (r₂.den γ) (P₂.sat γ))) :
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
    exact (Proofs.agree hM hN (hs γ)
      ((LTyR.arr A Q₁ φ₁).supports_post γ) ((LTyR.arr B Q₂ φ₂).supports_post γ)
      (h₁ γ) (h₂ γ) (hb γ) (k := fun p => r.den ((γ, p.1), p.2))
      (funSupports_cont₂ r γ id id (fun _ _ => rfl) (fun _ _ => rfl))).frame (F.sat γ)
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

theorem Proofs.m8
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Δ : Ctx S} {z : S.LTy} (L : LTyR I Δ z) (r r' : RTm I Δ z .reg) (P : Assn I Δ),
      Sg.ax L r r' P → EqReg L r r' P)
    {L : LTyR I Γ l} {A B : S.Ty} {Q₁ : Assn I (A :: Γ)} {Q₂ : Assn I (B :: Γ)}
    {P₁ P₂ F : Assn I Γ} {r₁ : RTm I Γ (.arr A) .reg} {r₂ : RTm I Γ (.arr B) .reg}
    {r : RTm I (B :: A :: Γ) l .reg} {m₁ m₂ m : Mode} {φ₁ φ₂ : Fx}
    {ε₁ ε₂ : 𝓔.E Γ} {ε : 𝓔.E (B :: A :: Γ)}
    (d₁ : Der Sg 𝓔 (.reg m₁ (.arr A Q₁ φ₁) r₁ P₁ ε₁))
    (d₂ : Der Sg 𝓔 (.reg m₂ (.arr B Q₂ φ₂) r₂ P₂ ε₂))
    (d : Der Sg 𝓔 (.reg m L.wk.wk r ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk) ε))
    (hs : ∀ γ, Separated I.M (r₁.den γ) (r₂.den γ) (P₁.sat γ) (P₂.sat γ))
    (hb : (m₁ = .tot ∧ m₂ = .tot) ∨
      ∀ γ, FiniteOn I.M (r₁.den γ) (P₁.sat γ) ∧ FiniteOn I.M (r₂.den γ) (P₂.sat γ)) :
    EqReg L (.slet (.lam (.slet (.lam r) r₂.wk)) r₁)
      (.slet (.lam (.slet (.lam (r.ren Ren.swap)) r₁.wk)) r₂) ((P₁.star P₂).star F) := by
  have h₁ := Der.sound hE hI hW1 hW2 hSg hAx d₁
  have h₂ := Der.sound hE hI hW1 hW2 hSg hAx d₂
  have h := Der.sound hE hI hW1 hW2 hSg hAx d
  apply Proofs.eqReg hE hI hW1 (ValidReg.typ h₁) (ValidReg.typ h₂) (ValidReg.typ h) hs
  intro γ
  rcases hb with ⟨rfl, rfl⟩ | f
  · exact .inl ⟨(h₁ γ).1, (h₂ γ).1⟩
  · exact .inr (f γ)

end SSA.FiniteExchange
