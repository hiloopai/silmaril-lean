module

public import Silmaril.SSA.Krishnaswami9BA.Conc.CtxRen.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Ctx.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Ren.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/CtxRen.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

namespace CCtx

variable {T : ThrModel I 𝒩} {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy}

/-- The context of the hole, after a renaming of the context. -/
noncomputable def renCtx : {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} →
    CCtx T Γ' ξ' l' Γ ξ l P →
    {Δ : Ctx S} → {ζ : Comp Δ} → MRen ξ ζ → Ctx S
  | _, _, _, _, .hole, Δ, _, _ => Δ
  | _, _, _, _, .fst C, _, _, ρ => renCtx C ρ
  | _, _, _, _, .snd C, _, _, ρ => renCtx C ρ
  | _, _, _, _, .pairL C _, _, _, ρ => renCtx C ρ
  | _, _, _, _, .pairR _ C, _, _, ρ => renCtx C ρ
  | _, _, _, _, .lam C, _, _, ρ => renCtx C ρ.liftC
  | _, _, _, _, .fixL C _, _, _, ρ => renCtx C ρ
  | _, _, _, _, .fixR _ C, _, _, ρ => renCtx C ρ
  | _, _, _, _, .app C _, _, _, ρ => renCtx C ρ
  | _, _, _, _, .let_ _ C, _, _, ρ => renCtx C ρ.liftC
  | _, _, _, _, .op _ _ C, _, _, ρ => renCtx C ρ.liftC
  | _, _, _, _, .letpair _ C, _, _, ρ => renCtx C ρ.liftC.liftC
  | _, _, _, _, .caseL _ C _, _, _, ρ => renCtx C ρ.liftC
  | _, _, _, _, .caseR _ _ C, _, _, ρ => renCtx C ρ.liftC
  | _, _, _, _, .sletL C _, _, _, ρ => renCtx C ρ
  | _, _, _, _, .sletR _ C, _, _, ρ => renCtx C ρ
  | _, _, _, _, .observe _ _ C, _, _, ρ => renCtx C ρ.liftG
  | _, _, _, _, .forkL _ _ C _, _, _, ρ => renCtx C ρ
  | _, _, _, _, .forkR _ _ _ C, _, _, ρ => renCtx C ρ.liftC
  | _, _, _, _, .join _ C, _, _, ρ => renCtx C ρ
  | _, _, _, _, .detach _ C, _, _, ρ => renCtx C ρ
  | _, _, _, _, .newlock _ C, _, _, ρ => renCtx C ρ.liftC
  | _, _, _, _, .acquire _ C, _, _, ρ => renCtx C ρ
  | _, _, _, _, .release _ C, _, _, ρ => renCtx C ρ
  | _, _, _, _, .destroy _ C, _, _, ρ => renCtx C ρ

/-- The marking of the context of the hole, after a renaming of the context. -/
noncomputable def renMark : {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} →
    (C : CCtx T Γ' ξ' l' Γ ξ l P) →
    {Δ : Ctx S} → {ζ : Comp Δ} → (ρ : MRen ξ ζ) → Comp (C.renCtx ρ)
  | _, _, _, _, .hole, _, ζ, _ => ζ
  | _, _, _, _, .fst C, _, _, ρ => renMark C ρ
  | _, _, _, _, .snd C, _, _, ρ => renMark C ρ
  | _, _, _, _, .pairL C _, _, _, ρ => renMark C ρ
  | _, _, _, _, .pairR _ C, _, _, ρ => renMark C ρ
  | _, _, _, _, .lam C, _, _, ρ => renMark C ρ.liftC
  | _, _, _, _, .fixL C _, _, _, ρ => renMark C ρ
  | _, _, _, _, .fixR _ C, _, _, ρ => renMark C ρ
  | _, _, _, _, .app C _, _, _, ρ => renMark C ρ
  | _, _, _, _, .let_ _ C, _, _, ρ => renMark C ρ.liftC
  | _, _, _, _, .op _ _ C, _, _, ρ => renMark C ρ.liftC
  | _, _, _, _, .letpair _ C, _, _, ρ => renMark C ρ.liftC.liftC
  | _, _, _, _, .caseL _ C _, _, _, ρ => renMark C ρ.liftC
  | _, _, _, _, .caseR _ _ C, _, _, ρ => renMark C ρ.liftC
  | _, _, _, _, .sletL C _, _, _, ρ => renMark C ρ
  | _, _, _, _, .sletR _ C, _, _, ρ => renMark C ρ
  | _, _, _, _, .observe _ _ C, _, _, ρ => renMark C ρ.liftG
  | _, _, _, _, .forkL _ _ C _, _, _, ρ => renMark C ρ
  | _, _, _, _, .forkR _ _ _ C, _, _, ρ => renMark C ρ.liftC
  | _, _, _, _, .join _ C, _, _, ρ => renMark C ρ
  | _, _, _, _, .detach _ C, _, _, ρ => renMark C ρ
  | _, _, _, _, .newlock _ C, _, _, ρ => renMark C ρ.liftC
  | _, _, _, _, .acquire _ C, _, _, ρ => renMark C ρ
  | _, _, _, _, .release _ C, _, _, ρ => renMark C ρ
  | _, _, _, _, .destroy _ C, _, _, ρ => renMark C ρ

/-- The renaming at the hole: the renaming of the context, under the binders above the hole. -/
noncomputable def renHole : {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} →
    (C : CCtx T Γ' ξ' l' Γ ξ l P) →
    {Δ : Ctx S} → {ζ : Comp Δ} → (ρ : MRen ξ ζ) → MRen ξ' (C.renMark ρ)
  | _, _, _, _, .hole, _, _, ρ => ρ
  | _, _, _, _, .fst C, _, _, ρ => renHole C ρ
  | _, _, _, _, .snd C, _, _, ρ => renHole C ρ
  | _, _, _, _, .pairL C _, _, _, ρ => renHole C ρ
  | _, _, _, _, .pairR _ C, _, _, ρ => renHole C ρ
  | _, _, _, _, .lam C, _, _, ρ => renHole C ρ.liftC
  | _, _, _, _, .fixL C _, _, _, ρ => renHole C ρ
  | _, _, _, _, .fixR _ C, _, _, ρ => renHole C ρ
  | _, _, _, _, .app C _, _, _, ρ => renHole C ρ
  | _, _, _, _, .let_ _ C, _, _, ρ => renHole C ρ.liftC
  | _, _, _, _, .op _ _ C, _, _, ρ => renHole C ρ.liftC
  | _, _, _, _, .letpair _ C, _, _, ρ => renHole C ρ.liftC.liftC
  | _, _, _, _, .caseL _ C _, _, _, ρ => renHole C ρ.liftC
  | _, _, _, _, .caseR _ _ C, _, _, ρ => renHole C ρ.liftC
  | _, _, _, _, .sletL C _, _, _, ρ => renHole C ρ
  | _, _, _, _, .sletR _ C, _, _, ρ => renHole C ρ
  | _, _, _, _, .observe _ _ C, _, _, ρ => renHole C ρ.liftG
  | _, _, _, _, .forkL _ _ C _, _, _, ρ => renHole C ρ
  | _, _, _, _, .forkR _ _ _ C, _, _, ρ => renHole C ρ.liftC
  | _, _, _, _, .join _ C, _, _, ρ => renHole C ρ
  | _, _, _, _, .detach _ C, _, _, ρ => renHole C ρ
  | _, _, _, _, .newlock _ C, _, _, ρ => renHole C ρ.liftC
  | _, _, _, _, .acquire _ C, _, _, ρ => renHole C ρ
  | _, _, _, _, .release _ C, _, _, ρ => renHole C ρ
  | _, _, _, _, .destroy _ C, _, _, ρ => renHole C ρ

/-- Rename the value variables of a context. -/
noncomputable def ren : {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} →
    (C : CCtx T Γ' ξ' l' Γ ξ l P) →
    {Δ : Ctx S} → {ζ : Comp Δ} → (ρ : MRen ξ ζ) → CCtx T (C.renCtx ρ) (C.renMark ρ) l' Δ ζ l P
  | _, _, _, _, .hole, _, _, _ => .hole
  | _, _, _, _, .fst C, _, _, ρ => .fst (ren C ρ)
  | _, _, _, _, .snd C, _, _, ρ => .snd (ren C ρ)
  | _, _, _, _, .pairL C s, _, _, ρ => .pairL (ren C ρ) (s.ren ρ)
  | _, _, _, _, .pairR t C, _, _, ρ => .pairR (t.ren ρ) (ren C ρ)
  | _, _, _, _, .lam C, _, _, ρ => .lam (ren C ρ.liftC)
  | _, _, _, _, .fixL C t, _, _, ρ => .fixL (ren C ρ) (t.ren ρ)
  | _, _, _, _, .fixR s C, _, _, ρ => .fixR (s.ren ρ) (ren C ρ)
  | _, _, _, _, .app C v, _, _, ρ => .app (ren C ρ) (v.ren ρ.val)
  | _, _, _, _, .let_ v C, _, _, ρ => .let_ (v.ren ρ.val) (ren C ρ.liftC)
  | _, _, _, _, .op f v C, _, _, ρ => .op f (v.ren ρ.val) (ren C ρ.liftC)
  | _, _, _, _, .letpair v C, _, _, ρ => .letpair (v.ren ρ.val) (ren C ρ.liftC.liftC)
  | _, _, _, _, .caseL v C r₂, _, _, ρ => .caseL (v.ren ρ.val) (ren C ρ.liftC) (r₂.ren ρ.liftC)
  | _, _, _, _, .caseR v r₁ C, _, _, ρ => .caseR (v.ren ρ.val) (r₁.ren ρ.liftC) (ren C ρ.liftC)
  | _, _, _, _, .sletL C u, _, _, ρ => .sletL (ren C ρ) (u.ren ρ)
  | _, _, _, _, .sletR t C, _, _, ρ => .sletR (t.ren ρ) (ren C ρ)
  | _, _, _, _, .observe A Q C, _, _, ρ => .observe A (Q.ren ρ.all.lift) (ren C ρ.liftG)
  | _, _, _, _, .forkL P Q C r₂, _, _, ρ =>
    .forkL (P.ren ρ.all) (Q.ren ρ.all) (ren C ρ) (r₂.ren ρ.liftC)
  | _, _, _, _, .forkR P Q c C, _, _, ρ =>
    .forkR (P.ren ρ.all) (Q.ren ρ.all) (c.ren ρ) (ren C ρ.liftC)
  | _, _, _, _, .join v C, _, _, ρ => .join (v.ren ρ.val) (ren C ρ)
  | _, _, _, _, .detach v C, _, _, ρ => .detach (v.ren ρ.val) (ren C ρ)
  | _, _, _, _, .newlock R C, _, _, ρ => .newlock (R.ren ρ.all) (ren C ρ.liftC)
  | _, _, _, _, .acquire v C, _, _, ρ => .acquire (v.ren ρ.val) (ren C ρ)
  | _, _, _, _, .release v C, _, _, ρ => .release (v.ren ρ.val) (ren C ρ)
  | _, _, _, _, .destroy v C, _, _, ρ => .destroy (v.ren ρ.val) (ren C ρ)

end CCtx

end Ref

end SSA.Designated
