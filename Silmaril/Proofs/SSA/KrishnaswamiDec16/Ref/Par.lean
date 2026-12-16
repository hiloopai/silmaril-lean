module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.Par.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Par.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S}

theorem proof_par_post_subD16 {A B : S.Ty} {Q₁ : AssnD16 I (A :: Γ)} {Q₂ : AssnD16 I (B :: Γ)} {F : AssnD16 I Γ}
    {φ₁ φ₂ : Fx} (γ : I.env Γ) (p : I.ty A × I.ty B) :
    {h | (p, h) ∈ starPost (Machine.parPost 𝔸 ((LTyRD16.arr A Q₁ φ₁).post γ)
        ((LTyRD16.arr B Q₂ φ₂).post γ)) (F.sat γ)} ⊆
      ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk).sat
        (((γ, p.1), p.2) : I.env (B :: A :: Γ)) := by
  rintro h ⟨k, f, ⟨k₁, k₂, hj, h₁, h₂⟩, hf, hjf⟩
  refine ⟨k, f, ⟨k₁, k₂, h₁, ?_, hj⟩, hf, hjf⟩
  show k₂ ∈ Q₂.sat (I.renEnv Ren.wk.lift (((γ, p.1), p.2) : I.env (B :: A :: Γ)))
  rw [I.renEnv_lift, I.renEnv_wk]
  exact h₂

theorem ValidRegD16.proof_par (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {l : S.LTy}
    {L : LTyRD16 I Γ l} {A B : S.Ty} {Q₁ : AssnD16 I (A :: Γ)} {Q₂ : AssnD16 I (B :: Γ)}
    {P₁ P₂ F : AssnD16 I Γ} {r₁ : RTmD16 I Γ (.arr A) .reg} {r₂ : RTmD16 I Γ (.arr B) .reg}
    {r : RTmD16 I (B :: A :: Γ) l .reg} {m₁ m₂ m : Mode} {ε₁ ε₂ ε φ₁ φ₂ : Fx}
    (h₁ : ValidRegD16 m₁ (.arr A Q₁ φ₁) r₁ P₁ ε₁) (h₂ : ValidRegD16 m₂ (.arr B Q₂ φ₂) r₂ P₂ ε₂)
    (t₁ : r₁.Thr) (t₂ : r₂.Thr)
    (h : ValidRegD16 m L.wk.wk r ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk) ε) :
    ValidRegD16 .part L (.par r₁ r₂ r) ((P₁.star P₂).star F) Fx.none := fun γ => by
  have hM := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have ht := Machine.Thread.inter I.sch hM hW1 (I.tAct_persAct hW1) (Or.inr rfl)
    (h₁.thread t₁ γ) (h₂.thread t₂ γ)
  obtain ⟨s, hs⟩ := ht.sup
  obtain ⟨sQ, hQ⟩ := ht.supQ
  have hfr := Machine.Triple.frame hQ (F.supports γ) ht.triple
  refine Machine.holdsL_none_iff.2 ?_
  have hQF : Supports (↑(sQ ∪ supp γ) : Set 𝔸) (starPost (Machine.parPost 𝔸
      ((LTyRD16.arr A Q₁ φ₁).post γ) ((LTyRD16.arr B Q₂ φ₂).post γ)) (F.sat γ)) := by
    rw [Finset.coe_union]
    exact supports_starPost hQ (F.supports γ)
  refine Machine.Triple.bind hM hs hQF (L.supports_post γ) hfr fun p => ?_
  have hk := (h ((γ, p.1), p.2)).triple
  rw [LTyRD16.post_wk, LTyRD16.post_wk] at hk
  exact fun h₀ hh => hk h₀ (proof_par_post_subD16 γ p hh)

theorem RTmD16.proof_acts_den (hL : ∀ a, I.mach.LocalAct a) : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} →
    (t : RTmD16 I Γ l P) → t.Wf → (γ : I.env Γ) → SemActsD16 I l P (t.den γ)
  | _, _, _, .stoup, _, _ => fun e => Machine.Acts.ret _ e
  | _, _, _, .fst t, h, γ => fun e => proof_acts_den hL t h γ (.inl e)
  | _, _, _, .snd t, h, γ => fun e => proof_acts_den hL t h γ (.inr e)
  | _, _, _, .pair t s, h, γ => fun e =>
      match e with
      | .inl e => proof_acts_den hL t h.1 γ e
      | .inr e => proof_acts_den hL s h.2 γ e
  | _, _, _, .top, _, _ => fun e => e.elim
  | _, _, _, .lam r, h, γ => fun a => proof_acts_den hL r h (γ, a)
  | _, _, _, .fix s t, h, γ => fun e =>
      (Machine.Acts.dagger (fun x => proof_acts_den hL t h.2 γ x) e).bind fun x =>
        proof_acts_den hL s h.1 γ x
  | _, _, _, .app t v, h, γ => proof_acts_den hL t h γ (I.val v γ)
  | _, _, _, .let_ v r, h, γ => proof_acts_den hL r h (γ, I.val v γ)
  | _, _, _, .op f v r, h, γ =>
      (Machine.Acts.op (Or.inl (.loc (.base ⟨f, I.val v γ⟩ (hL _))))).bind fun a =>
        proof_acts_den hL r h (γ, a)
  | _, _, _, .letpair v r, h, γ => proof_acts_den hL r h ((γ, (I.val v γ).1), (I.val v γ).2)
  | _, _, _, .case v r₁ r₂, h, γ => by
      simp only [RTmD16.den]
      cases I.val v γ with
      | inl a => exact proof_acts_den hL r₁ h.1 (γ, a)
      | inr b => exact proof_acts_den hL r₂ h.2 (γ, b)
  | _, _, _, .abort v, _, γ => (I.val v γ).elim
  | _, _, .lab _, .slet t u, h, γ => fun e =>
      (proof_acts_den hL u h.2 γ e).bind fun x => proof_acts_den hL t h.1 γ x
  | _, _, .reg, .slet t u, h, γ =>
      (proof_acts_den hL u h.2 γ).bind fun x => proof_acts_den hL t h.1 γ x
  | _, _, _, .inhale A P r, h, γ =>
      (Machine.Acts.op (Or.inl (.inhale (P.fam γ)))).bind fun a => proof_acts_den hL r h (γ, a)
  | _, _, _, .exhale A P r, h, γ =>
      (Machine.Acts.op (Or.inl (.loc (.exhale (P.fam γ) (h.1 γ))))).bind fun a =>
        proof_acts_den hL r h.2 (γ, a)
  | _, _, _, .observe A P r, h, γ =>
      (Machine.Acts.op (Or.inl (.loc (.observe (P.fam γ) (h.1 γ))))).bind fun a =>
        proof_acts_den hL r h.2 (γ, a)
  | _, _, _, .new r, h, γ =>
      (Machine.Acts.op (Or.inl (.loc .new))).bind fun a => proof_acts_den hL r h (γ, I.ofName a)
  | _, _, _, .par r₁ r₂ r, h, γ =>
      (Machine.Acts.inter I.sch (Or.inr rfl) (proof_acts_den hL r₁ h.1 γ)
        (proof_acts_den hL r₂ h.2.1 γ)).bind fun p => proof_acts_den hL r h.2.2 ((γ, p.1), p.2)

end Ref

end SSA
