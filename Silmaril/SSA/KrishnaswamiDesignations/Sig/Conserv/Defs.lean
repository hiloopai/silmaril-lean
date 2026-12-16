module

public import Silmaril.SSA.Krishnaswami599.Sig.Conserv.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Sig.EEqv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Sig/Conserv.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

variable {S : Sig}

namespace ETm

variable {𝒩 : S.ThrDes} {Γ Δ : Ctx S} {L L₀ : S.LTy} {P : S.CTy}

/-- An erased term as a term of λ_lab: each thread former is `LTm.omega`. -/
def collapse : {Γ : Ctx S} → {L : S.LTy} → {P : S.CTy} → ETm 𝒩 Γ L P → LTm S Γ L P
  | _, _, _, .stoup => .stoup
  | _, _, _, .fst t => .fst t.collapse
  | _, _, _, .snd t => .snd t.collapse
  | _, _, _, .pair t s => .pair t.collapse s.collapse
  | _, _, _, .top => .top
  | _, _, _, .lam r => .lam r.collapse
  | _, _, _, .fix s t => .fix s.collapse t.collapse
  | _, _, _, .app t v => .app t.collapse v
  | _, _, _, .let_ v r => .let_ v r.collapse
  | _, _, _, .op f v r => .op f v r.collapse
  | _, _, _, .letpair v r => .letpair v r.collapse
  | _, _, _, .case v r₁ r₂ => .case v r₁.collapse r₂.collapse
  | _, _, _, .abort v => .abort v
  | _, _, _, .slet t u => .slet t.collapse u.collapse
  | _, _, _, .fork _ _ => LTm.omega
  | _, _, _, .join _ _ => LTm.omega
  | _, _, _, .detach _ _ => LTm.omega
  | _, _, _, .newlock _ => LTm.omega
  | _, _, _, .acquire _ _ => LTm.omega
  | _, _, _, .release _ _ => LTm.omega
  | _, _, _, .destroy _ _ => LTm.omega

theorem collapse_ren (u : ETm 𝒩 Γ L P) (ρ : Ren Γ Δ) :
    (u.ren ρ).collapse = u.collapse.ren ρ := by
  induction u generalizing Δ <;> simp_all [collapse, LTm.ren, ETm.ren, LTm.omega, Tm.ren]

theorem collapse_subst (u : ETm 𝒩 Γ L P) (σ : Subst Γ Δ) :
    (u.subst σ).collapse = u.collapse.subst σ := by
  induction u generalizing Δ <;> simp_all [collapse, LTm.subst, ETm.subst, LTm.omega, Tm.subst]

theorem collapse_ssubst (u : ETm 𝒩 Γ L P) (θ : ETm 𝒩 Γ L₀ (.lab L)) :
    (u.ssubst θ).collapse = u.collapse.ssubst θ.collapse := by
  induction u generalizing L₀ <;>
    simp_all [collapse, LTm.ssubst, ETm.ssubst, LTm.omega, collapse_ren]

/-- The collapse of a term of λ_lab is the term. -/
@[simp]
theorem collapse_toE (u : LTm S Γ L P) : (u.toDesignated 𝒩).collapse = u := by
  induction u <;> simp_all [collapse, _root_.SSA.LTm.toDesignated]

end ETm

end SSA.Designated
