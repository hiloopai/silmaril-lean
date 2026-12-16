module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.Embed.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Rules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Embed.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.ModelD16 𝔸 S W}

open Ref

/-- **The embedding** of a term of λ_lab in the calculus with threads. -/
def LTm.emb9BA (T : ThrModelD16 I) : {Γ : Ctx S} → {L : S.LTy} → {P : S.CTy} → LTm S Γ L P →
    CTm9BA T Γ (Comp.all9BA Γ) L P
  | _, _, _, .stoup => .stoup
  | _, _, _, .fst t => .fst (t.emb9BA T)
  | _, _, _, .snd t => .snd (t.emb9BA T)
  | _, _, _, .pair t s => .pair (t.emb9BA T) (s.emb9BA T)
  | _, _, _, .top => .top
  | _, _, _, .lam r => .lam (r.emb9BA T)
  | _, _, _, .fix s t => .fix (s.emb9BA T) (t.emb9BA T)
  | _, _, _, .app t v => .app (t.emb9BA T) v.ofAll
  | _, _, _, .let_ v r => .let_ v.ofAll (r.emb9BA T)
  | _, _, _, .op f v r => .op f v.ofAll (r.emb9BA T)
  | _, _, _, .letpair v r => .letpair v.ofAll (r.emb9BA T)
  | _, _, _, .case v r₁ r₂ => .case v.ofAll (r₁.emb9BA T) (r₂.emb9BA T)
  | _, _, _, .abort v => .abort v.ofAll
  | _, _, _, .slet t u => .slet (t.emb9BA T) (u.emb9BA T)

namespace LTm

variable {T : ThrModelD16 I} {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {L L₀ : S.LTy} {P : S.CTy}

theorem emb_ren9BA (u : LTm S Γ L P) (ρ : Ren Γ Δ) :
    (u.ren ρ).emb9BA T = (u.emb9BA T).ren (MRen.ofAll ρ) := by
  induction u generalizing Δ <;>
    simp_all [LTm.emb9BA, LTm.ren, CTm9BA.ren, Tm.ofAll_ren, MRen.ofAll_lift]

theorem emb_subst9BA (u : LTm S Γ L P) (σ : Subst Γ Δ) :
    (u.subst σ).emb9BA T = (u.emb9BA T).subst (MSubst.ofAll σ) := by
  induction u generalizing Δ <;>
    simp_all [LTm.emb9BA, LTm.subst, CTm9BA.subst, Tm.ofAll_subst, MSubst.ofAll_lift]

theorem emb_wk {A : S.Ty} (u : LTm S Γ L P) : (u.wk (B := A)).emb9BA T = (u.emb9BA T).wk := by
  show (u.ren Ren.wk).emb9BA T = _
  rw [emb_ren9BA, MRen.ofAll_wk]

theorem emb_subst₁ {A : S.Ty} (u : LTm S (A :: Γ) L P) (v : Tm S .pure Γ A) :
    (u.subst₁ v).emb9BA T = (u.emb9BA T).subst₁ v.ofAll := by
  show (u.subst _).emb9BA T = _
  rw [emb_subst9BA, MSubst.ofAll_cons, MSubst.ofAll_id]

theorem emb_subst₂ {A B : S.Ty} (u : LTm S (B :: A :: Γ) L P) (v : Tm S .pure Γ A)
    (w : Tm S .pure Γ B) : (u.subst₂ v w).emb9BA T = (u.emb9BA T).subst₂ v.ofAll w.ofAll := by
  show (u.subst _).emb9BA T = _
  rw [emb_subst9BA, MSubst.ofAll_cons, MSubst.ofAll_cons, MSubst.ofAll_id]

theorem emb_substTop {A A' : S.Ty} (u : LTm S (A' :: Γ) L P) (h : Tm S .pure (A :: Γ) A') :
    (u.substTop h).emb9BA T = (u.emb9BA T).substTop h.ofAll := by
  show (u.subst _).emb9BA T = _
  rw [emb_subst9BA, MSubst.ofAll_cons, MSubst.ofAll_wk]

theorem emb_subst_pair {A B : S.Ty} (u : LTm S (.prod A B :: Γ) L P) :
    (u.subst Subst.pair).emb9BA T = (u.emb9BA T).subst MSubst.pair := by
  rw [emb_subst9BA, MSubst.ofAll_pair]

theorem emb_ssubst9BA (u : LTm S Γ L P) (θ : Lbl S Γ L₀ L) :
    (u.ssubst θ).emb9BA T = (u.emb9BA T).ssubst (θ.emb9BA T) := by
  induction u generalizing L₀ <;> simp_all [LTm.emb9BA, LTm.ssubst, CTm9BA.ssubst, emb_wk]

end LTm

namespace Ref

variable {T : ThrModelD16 I}

/-- **The erasure `⌊r⌋` of (S1)**: the term of λ_lab without the ghost code of `r`, over the
computational variables of `r`.  It is defined if `r` has no thread former.  A ghost variable is
not a variable of the erasure, so that `observe` is erased with no condition on its body. -/
def CTm9BA.erase : {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} → CTm9BA T Γ ξ l P →
    Option (LTm S ξ.ctx l P)
  | _, _, _, _, .stoup => some .stoup
  | _, _, _, _, .fst t => t.erase.map .fst
  | _, _, _, _, .snd t => t.erase.map .snd
  | _, _, _, _, .pair t s => t.erase.bind fun t' => s.erase.map (.pair t')
  | _, _, _, _, .top => some .top
  | _, _, _, _, .lam r => r.erase.map .lam
  | _, _, _, _, .fix s t => s.erase.bind fun s' => t.erase.map (.fix s')
  | _, _, _, _, .app t v => t.erase.map fun t' => .app t' v
  | _, _, _, _, .let_ v r => r.erase.map (.let_ v)
  | _, _, _, _, .op f v r => r.erase.map (.op f v)
  | _, _, _, _, .letpair v r => r.erase.map (.letpair v)
  | _, _, _, _, .case v r₁ r₂ => r₁.erase.bind fun a => r₂.erase.map (.case v a)
  | _, _, _, _, .abort v => some (.abort v)
  | _, _, _, _, .slet t u => t.erase.bind fun t' => u.erase.map (.slet t')
  | _, _, _, _, .observe _ _ r => r.erase
  | _, _, _, _, .fork _ _ _ _ => none
  | _, _, _, _, .join _ _ => none
  | _, _, _, _, .detach _ _ => none
  | _, _, _, _, .newlock _ _ => none
  | _, _, _, _, .acquire _ _ => none
  | _, _, _, _, .release _ _ => none
  | _, _, _, _, .destroy _ _ => none

end Ref

end SSA
