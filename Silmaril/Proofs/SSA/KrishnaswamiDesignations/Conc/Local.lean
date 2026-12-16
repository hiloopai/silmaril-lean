module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Local.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/Local.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

namespace CTm

theorem proof_den_local (hL : ∀ a, I.mach.LocalAct a) (hW1 : NomSepAlg.W1 𝔸 W) :
    {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} → (t : CTm T Γ ξ l P) → t.Local →
    (γ : I.env Γ) → CSemLocal T l P (t.den γ)
  | _, _, _, _, .stoup, _, _ => fun e => Machine.Acts.ret _ e
  | _, _, _, _, .fst t, h, γ => fun e => proof_den_local hL hW1 t h γ (.inl e)
  | _, _, _, _, .snd t, h, γ => fun e => proof_den_local hL hW1 t h γ (.inr e)
  | _, _, _, _, .pair t s, h, γ => fun e =>
      match e with
      | .inl e => proof_den_local hL hW1 t h.1 γ e
      | .inr e => proof_den_local hL hW1 s h.2 γ e
  | _, _, _, _, .top, _, _ => fun e => e.elim
  | _, _, _, _, .lam r, h, γ => fun a => proof_den_local hL hW1 r h (γ, a)
  | _, _, _, _, .fix s t, h, γ => fun e => by
      simp only [den]
      exact (Machine.Acts.dagger (fun x => proof_den_local hL hW1 t h.2 γ x) e).bind
        (proof_den_local hL hW1 s h.1 γ)
  | _, _, _, _, .app t v, h, γ => by
      simp only [den]
      exact proof_den_local hL hW1 t h γ _
  | _, _, _, _, .let_ v r, h, γ => by
      simp only [den]
      exact proof_den_local hL hW1 r h (γ, I.val v.lg γ)
  | _, _, _, _, .op f v r, h, γ => by
      simp only [den]
      exact (Machine.acts_thrF (localNode_model hL hW1) _).bind fun a =>
        proof_den_local hL hW1 r h (γ, a)
  | _, _, _, _, .letpair v r, h, γ => by
      simp only [den]
      exact proof_den_local hL hW1 r h ((γ, (I.val v.lg γ).1), (I.val v.lg γ).2)
  | _, _, _, _, .case v r₁ r₂, h, γ => by
      simp only [den]
      cases hv : I.val v.lg γ with
      | inl a => exact proof_den_local hL hW1 r₁ h.1 (γ, a)
      | inr b => exact proof_den_local hL hW1 r₂ h.2 (γ, b)
  | _, _, _, _, .abort v, _, γ => (I.val v.lg γ).elim
  | _, _, _, .lab _, .slet t u, h, γ => fun e => by
      simp only [den]
      exact (proof_den_local hL hW1 u h.2 γ e).bind (proof_den_local hL hW1 t h.1 γ)
  | _, _, _, .reg, .slet t u, h, γ => by
      simp only [den]
      have h1 : Machine.Acts (I.Mt.LocalNode T.Fml) (den u γ) := proof_den_local hL hW1 u h.2 γ
      exact h1.bind (proof_den_local hL hW1 t h.1 γ)
  | _, _, _, _, .observe A P r, h, γ => by
      simp only [den]
      exact (Machine.acts_thrF (localNode_model hL hW1) _).bind fun a =>
        proof_den_local hL hW1 r h (γ, a)
  | _, _, _, _, .fork _ _ _ _, h, _ => h.elim
  | _, _, _, _, .join _ _, h, _ => h.elim
  | _, _, _, _, .detach _ _, h, _ => h.elim
  | _, _, _, _, .newlock _ _, h, _ => h.elim
  | _, _, _, _, .acquire _ _, h, _ => h.elim
  | _, _, _, _, .release _ _, h, _ => h.elim
  | _, _, _, _, .destroy _ _, h, _ => h.elim

end CTm

end Ref

end SSA.Designated
