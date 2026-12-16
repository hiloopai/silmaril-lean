module

public import Silmaril.SSA.KrishnaswamiB387.Conc.Local.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Local.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

universe u

open _root_.SSA.Tree in
theorem proof_acts_thrF {𝔸 Fml : Type u} {S : ActSig.{u}} {X : Type u}
    {𝒜 : (thrSigF 𝔸 Fml S).Act → Prop} (h𝒜 : ∀ a : S.Act, 𝒜 ⟨.inl a.kind, a.arg⟩)
    (c : Tree S.R X) : Acts 𝒜 (thrF c : Tree (thrSigF 𝔸 Fml S).R X) :=
  ⟨fun c' => ∃ c : Tree S.R X, c' = thrF c, ⟨c, rfl⟩, fun c' a' κ' hc' e => by
    obtain ⟨c, rfl⟩ := hc'
    rcases Tree.cases c with rfl | ⟨y, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [thrF_bot] at e
      exact (bot_ne_node _ _ e).elim
    · rw [thrF_ret] at e
      exact (ret_ne_node _ _ _ e).elim
    · rw [thrF_node] at e
      obtain rfl := node_act_inj e
      obtain rfl := node_inj e
      exact ⟨h𝒜 a, fun r => ⟨κ r, rfl⟩⟩⟩

end Machine

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

theorem proof_localNode_model (hL : ∀ a, I.mach.LocalAct a) (hW1 : NomSepAlg.W1 𝔸 W) (a : I.sig.Act) :
    I.Mt.LocalNode T.Fml (⟨.inl a.kind, a.arg⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) :=
  ⟨a.kind, a.arg, rfl, ModelD16.mt_localAct hL hW1 ⟨a.kind, a.arg⟩⟩

namespace CTmD16

theorem proof_den_local (hL : ∀ a, I.mach.LocalAct a) (hW1 : NomSepAlg.W1 𝔸 W) :
    {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → (t : CTmD16 T Γ l P) → t.Local →
    (γ : I.env Γ) → CSemLocal T l P (t.den γ)
  | _, _, _, .stoup, _, _ => fun e => Machine.Acts.ret _ e
  | _, _, _, .fst t, h, γ => fun e => proof_den_local hL hW1 t h γ (.inl e)
  | _, _, _, .snd t, h, γ => fun e => proof_den_local hL hW1 t h γ (.inr e)
  | _, _, _, .pair t s, h, γ => fun e =>
      match e with
      | .inl e => proof_den_local hL hW1 t h.1 γ e
      | .inr e => proof_den_local hL hW1 s h.2 γ e
  | _, _, _, .top, _, _ => fun e => e.elim
  | _, _, _, .lam r, h, γ => fun a => proof_den_local hL hW1 r h (γ, a)
  | _, _, _, .fix s t, h, γ => fun e => by
      simp only [den]
      exact (Machine.Acts.dagger (fun x => proof_den_local hL hW1 t h.2 γ x) e).bind
        (proof_den_local hL hW1 s h.1 γ)
  | _, _, _, .app t v, h, γ => by
      simp only [den]
      exact proof_den_local hL hW1 t h γ _
  | _, _, _, .let_ v r, h, γ => by
      simp only [den]
      exact proof_den_local hL hW1 r h (γ, I.val v γ)
  | _, _, _, .op f v r, h, γ => by
      simp only [den]
      exact (Machine.proof_acts_thrF (proof_localNode_model hL hW1) _).bind fun a =>
        proof_den_local hL hW1 r h (γ, a)
  | _, _, _, .letpair v r, h, γ => by
      simp only [den]
      exact proof_den_local hL hW1 r h ((γ, (I.val v γ).1), (I.val v γ).2)
  | _, _, _, .case v r₁ r₂, h, γ => by
      simp only [den]
      cases hv : I.val v γ with
      | inl a => exact proof_den_local hL hW1 r₁ h.1 (γ, a)
      | inr b => exact proof_den_local hL hW1 r₂ h.2 (γ, b)
  | _, _, _, .abort v, _, γ => (I.val v γ).elim
  | _, _, .lab _, .slet t u, h, γ => fun e => by
      simp only [den]
      exact (proof_den_local hL hW1 u h.2 γ e).bind (proof_den_local hL hW1 t h.1 γ)
  | _, _, .reg, .slet t u, h, γ => by
      simp only [den]
      have h1 : Machine.Acts (I.Mt.LocalNode T.Fml) (den u γ) := proof_den_local hL hW1 u h.2 γ
      exact h1.bind (proof_den_local hL hW1 t h.1 γ)
  | _, _, _, .observe A P r, h, γ => by
      simp only [den]
      exact (Machine.proof_acts_thrF (proof_localNode_model hL hW1) _).bind fun a =>
        proof_den_local hL hW1 r h (γ, a)
  | _, _, _, .fork _ _ _ _, h, _ => h.elim
  | _, _, _, .join _ _, h, _ => h.elim
  | _, _, _, .detach _ _, h, _ => h.elim
  | _, _, _, .newlock _ _, h, _ => h.elim
  | _, _, _, .acquire _ _, h, _ => h.elim
  | _, _, _, .release _ _, h, _ => h.elim
  | _, _, _, .destroy _ _, h, _ => h.elim

end CTmD16

end Ref

end SSA
