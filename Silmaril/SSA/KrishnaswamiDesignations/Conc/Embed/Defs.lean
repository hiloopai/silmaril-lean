module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.Embed.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Rules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Embed.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Ref.Interpretation 𝔸 𝒟 W}

open Ref

/-- **The embedding** of a term of λ_lab in the calculus with threads. -/
noncomputable def LTm.emb (T : ThrModel I 𝒩) : {Γ : Ctx S} → {L : S.LTy} → {P : S.CTy} → LTm S Γ L P →
    CTm T Γ (Comp.all9BA Γ) L P
  | _, _, _, .stoup => .stoup
  | _, _, _, .fst t => .fst (LTm.emb T t)
  | _, _, _, .snd t => .snd (LTm.emb T t)
  | _, _, _, .pair t s => .pair (LTm.emb T t) (LTm.emb T s)
  | _, _, _, .top => .top
  | _, _, _, .lam r => .lam (LTm.emb T r)
  | _, _, _, .fix s t => .fix (LTm.emb T s) (LTm.emb T t)
  | _, _, _, .app t v => .app (LTm.emb T t) v.ofAll
  | _, _, _, .let_ v r => .let_ v.ofAll (LTm.emb T r)
  | _, _, _, .op f v r => .op f v.ofAll (LTm.emb T r)
  | _, _, _, .letpair v r => .letpair v.ofAll (LTm.emb T r)
  | _, _, _, .case v r₁ r₂ => .case v.ofAll (LTm.emb T r₁) (LTm.emb T r₂)
  | _, _, _, .abort v => .abort v.ofAll
  | _, _, _, .slet t u => .slet (LTm.emb T t) (LTm.emb T u)

namespace LTm

variable {T : ThrModel I 𝒩} {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {L L₀ : S.LTy} {P : S.CTy}

theorem emb_ren (u : LTm S Γ L P) (ρ : Ren Γ Δ) :
    LTm.emb T (u.ren ρ) = (LTm.emb T u).ren (MRen.ofAll ρ) := by
  induction u generalizing Δ <;>
    simp_all [LTm.emb, LTm.ren, Ref.CTm.ren, Tm.ofAll_ren, MRen.ofAll_lift]

theorem emb_subst (u : LTm S Γ L P) (σ : Subst Γ Δ) :
    LTm.emb T (u.subst σ) = (LTm.emb T u).subst (MSubst.ofAll σ) := by
  induction u generalizing Δ <;>
    simp_all [LTm.emb, LTm.subst, Ref.CTm.subst, Tm.ofAll_subst, MSubst.ofAll_lift]

theorem emb_wk {A : S.Ty} (u : LTm S Γ L P) : LTm.emb T (u.wk (B := A)) = (LTm.emb T u).wk := by
  show LTm.emb T (u.ren Ren.wk) = _
  rw [emb_ren, MRen.ofAll_wk]

theorem emb_subst₁ {A : S.Ty} (u : LTm S (A :: Γ) L P) (v : Tm S .pure Γ A) :
    LTm.emb T (u.subst₁ v) = (LTm.emb T u).subst₁ v.ofAll := by
  show LTm.emb T (u.subst _) = _
  rw [emb_subst, MSubst.ofAll_cons, MSubst.ofAll_id]

theorem emb_subst₂ {A B : S.Ty} (u : LTm S (B :: A :: Γ) L P) (v : Tm S .pure Γ A)
    (w : Tm S .pure Γ B) : LTm.emb T (u.subst₂ v w) = (LTm.emb T u).subst₂ v.ofAll w.ofAll := by
  show LTm.emb T (u.subst _) = _
  rw [emb_subst, MSubst.ofAll_cons, MSubst.ofAll_cons, MSubst.ofAll_id]

theorem emb_substTop {A A' : S.Ty} (u : LTm S (A' :: Γ) L P) (h : Tm S .pure (A :: Γ) A') :
    LTm.emb T (u.substTop h) = (LTm.emb T u).substTop h.ofAll := by
  show LTm.emb T (u.subst _) = _
  rw [emb_subst, MSubst.ofAll_cons, MSubst.ofAll_wk]

theorem emb_subst_pair {A B : S.Ty} (u : LTm S (.prod A B :: Γ) L P) :
    LTm.emb T (u.subst Subst.pair) = (LTm.emb T u).subst MSubst.pair := by
  rw [emb_subst, MSubst.ofAll_pair]

theorem emb_ssubst (u : LTm S Γ L P) (θ : Lbl S Γ L₀ L) :
    LTm.emb T (u.ssubst θ) = (LTm.emb T u).ssubst (LTm.emb T θ) := by
  induction u generalizing L₀ <;> simp_all [LTm.emb, LTm.ssubst, Ref.CTm.ssubst, emb_wk]

end LTm

namespace Ref

variable {T : ThrModel I 𝒩}

/-- **The erasure `⌊r⌋` of (S1)**: the term of λ_lab without the ghost code of `r`, over the
computational variables of `r`.  It is defined if `r` has no thread former.  A ghost variable is
not a variable of the erasure, so that `observe` is erased with no condition on its body. -/
noncomputable def CTm.erase : {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} → CTm T Γ ξ l P →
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

end SSA.Designated
