module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Erase.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Embed.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Sig.ETm.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/Erase.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- **The erasure `⌊t⌋`** of a term: the term without its ghost code and its annotations, over the
computational variables.  It is total and by the structure of the term: a value of the term is
over the computational variables, and the variable of `observe` is a ghost variable. -/
noncomputable def CTm.er : {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} → CTm T Γ ξ l P →
    ETm 𝒩 ξ.ctx l P
  | _, _, _, _, .stoup => .stoup
  | _, _, _, _, .fst t => .fst t.er
  | _, _, _, _, .snd t => .snd t.er
  | _, _, _, _, .pair t s => .pair t.er s.er
  | _, _, _, _, .top => .top
  | _, _, _, _, .lam r => .lam r.er
  | _, _, _, _, .fix s t => .fix s.er t.er
  | _, _, _, _, .app t v => .app t.er v
  | _, _, _, _, .let_ v r => .let_ v r.er
  | _, _, _, _, .op f v r => .op f v r.er
  | _, _, _, _, .letpair v r => .letpair v r.er
  | _, _, _, _, .case v r₁ r₂ => .case v r₁.er r₂.er
  | _, _, _, _, .abort v => .abort v
  | _, _, _, _, .slet t u => .slet t.er u.er
  | _, _, _, _, .observe _ _ r => r.er
  | _, _, _, _, .fork _ _ c r => .fork c.er r.er
  | _, _, _, _, .join v r => .join v r.er
  | _, _, _, _, .detach v r => .detach v r.er
  | _, _, _, _, .newlock _ r => .newlock r.er
  | _, _, _, _, .acquire v r => .acquire v r.er
  | _, _, _, _, .release v r => .release v r.er
  | _, _, _, _, .destroy v r => .destroy v r.er

namespace CTm

variable {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l l₀ : S.LTy} {P : S.CTy}

/-- Ghost code is erased: the erasure of `observe` is that of its body. -/
theorem er_observe {A : S.Ty} (Q : Assn I.toInterpretation (A :: Γ))
    (r : CTm T (A :: Γ) ξ.g l .reg) :
    (CTm.observe A Q r).er = r.er := rfl

/-- The erasure of a renaming is the renaming of the erasure on the computational variables. -/
theorem er_ren (t : CTm T Γ ξ l P) (ρ : MRen ξ ζ) : (t.ren ρ).er = t.er.ren ρ.val := by
  induction t generalizing Δ with
  | observe A Q r ih => exact ih ρ.liftG
  | _ => simp_all [CTm.ren, CTm.er, ETm.ren]

/-- **The erasure of a substitution** is the substitution of the erasure by the values for the
computational variables: the logical terms for the ghost variables are not seen. -/
theorem er_subst (t : CTm T Γ ξ l P) (σ : MSubst ξ ζ) : (t.subst σ).er = t.er.subst σ.val := by
  induction t generalizing Δ with
  | observe A Q r ih => exact ih σ.liftG
  | _ => simp_all [CTm.subst, CTm.er, ETm.subst]

theorem er_wk {A : S.Ty} (t : CTm T Γ ξ l P) : (t.wk (A := A)).er = t.er.wk :=
  er_ren t MRen.wkC

/-- **A ghost variable that is added is not seen.** -/
theorem er_wkG {A : S.Ty} (t : CTm T Γ ξ l P) : (t.wkG (A := A)).er = t.er := by
  rw [CTm.wkG, er_ren, MRen.wkG_val, ETm.ren_id]

/-- `⌊r[v/x]⌋ = ⌊r⌋[v/x]`, for a computational variable. -/
theorem er_subst₁ {A : S.Ty} (r : CTm T (A :: Γ) ξ.c l P) (v : Tm S .pure ξ.ctx A) :
    (r.subst₁ v).er = r.er.subst₁ v := by
  rw [CTm.subst₁, er_subst]
  rfl

/-- **A logical term for a ghost variable is not seen**: `⌊r[e/y]⌋ = ⌊r⌋` for `y` a ghost
variable. -/
theorem er_gsubst₁ {A : S.Ty} (r : CTm T (A :: Γ) ξ.g l P) (e : Tm S .pure Γ A) :
    (r.gsubst₁ e).er = r.er := by
  rw [CTm.gsubst₁, er_subst, MSubst.consG_val, MSubst.id_val, ETm.subst_id]

end CTm

end Ref

end SSA.Designated
