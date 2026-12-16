module

public import Silmaril.SSA.Krishnaswami.Conc.CtxRen.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Ctx.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Ren.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/CtxRen.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

namespace CCtxD16

variable {T : ThrModelD16 I} {Γ' : Ctx S} {l' : S.LTy}

/-- The context of the hole, after a renaming of the context. -/
def renCtx : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → CCtxD16 T Γ' l' Γ l P → {Δ : Ctx S} →
    Ren Γ Δ → Ctx S
  | _, _, _, .hole, Δ, _ => Δ
  | _, _, _, .fst C, _, ρ => renCtx C ρ
  | _, _, _, .snd C, _, ρ => renCtx C ρ
  | _, _, _, .pairL C _, _, ρ => renCtx C ρ
  | _, _, _, .pairR _ C, _, ρ => renCtx C ρ
  | _, _, _, .lam C, _, ρ => renCtx C ρ.lift
  | _, _, _, .fixL C _, _, ρ => renCtx C ρ
  | _, _, _, .fixR _ C, _, ρ => renCtx C ρ
  | _, _, _, .app C _, _, ρ => renCtx C ρ
  | _, _, _, .let_ _ C, _, ρ => renCtx C ρ.lift
  | _, _, _, .op _ _ C, _, ρ => renCtx C ρ.lift
  | _, _, _, .letpair _ C, _, ρ => renCtx C ρ.lift.lift
  | _, _, _, .caseL _ C _, _, ρ => renCtx C ρ.lift
  | _, _, _, .caseR _ _ C, _, ρ => renCtx C ρ.lift
  | _, _, _, .sletL C _, _, ρ => renCtx C ρ
  | _, _, _, .sletR _ C, _, ρ => renCtx C ρ
  | _, _, _, .observe _ _ C, _, ρ => renCtx C ρ.lift
  | _, _, _, .forkL _ _ C _, _, ρ => renCtx C ρ
  | _, _, _, .forkR _ _ _ C, _, ρ => renCtx C ρ.lift
  | _, _, _, .join _ C, _, ρ => renCtx C ρ
  | _, _, _, .detach _ C, _, ρ => renCtx C ρ
  | _, _, _, .newlock _ C, _, ρ => renCtx C ρ.lift
  | _, _, _, .acquire _ C, _, ρ => renCtx C ρ
  | _, _, _, .release _ C, _, ρ => renCtx C ρ
  | _, _, _, .destroy _ C, _, ρ => renCtx C ρ

/-- The renaming at the hole: the renaming of the context, under the binders above the hole. -/
def renHole : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → (C : CCtxD16 T Γ' l' Γ l P) → {Δ : Ctx S} →
    (ρ : Ren Γ Δ) → Ren Γ' (C.renCtx ρ)
  | _, _, _, .hole, _, ρ => ρ
  | _, _, _, .fst C, _, ρ => renHole C ρ
  | _, _, _, .snd C, _, ρ => renHole C ρ
  | _, _, _, .pairL C _, _, ρ => renHole C ρ
  | _, _, _, .pairR _ C, _, ρ => renHole C ρ
  | _, _, _, .lam C, _, ρ => renHole C ρ.lift
  | _, _, _, .fixL C _, _, ρ => renHole C ρ
  | _, _, _, .fixR _ C, _, ρ => renHole C ρ
  | _, _, _, .app C _, _, ρ => renHole C ρ
  | _, _, _, .let_ _ C, _, ρ => renHole C ρ.lift
  | _, _, _, .op _ _ C, _, ρ => renHole C ρ.lift
  | _, _, _, .letpair _ C, _, ρ => renHole C ρ.lift.lift
  | _, _, _, .caseL _ C _, _, ρ => renHole C ρ.lift
  | _, _, _, .caseR _ _ C, _, ρ => renHole C ρ.lift
  | _, _, _, .sletL C _, _, ρ => renHole C ρ
  | _, _, _, .sletR _ C, _, ρ => renHole C ρ
  | _, _, _, .observe _ _ C, _, ρ => renHole C ρ.lift
  | _, _, _, .forkL _ _ C _, _, ρ => renHole C ρ
  | _, _, _, .forkR _ _ _ C, _, ρ => renHole C ρ.lift
  | _, _, _, .join _ C, _, ρ => renHole C ρ
  | _, _, _, .detach _ C, _, ρ => renHole C ρ
  | _, _, _, .newlock _ C, _, ρ => renHole C ρ.lift
  | _, _, _, .acquire _ C, _, ρ => renHole C ρ
  | _, _, _, .release _ C, _, ρ => renHole C ρ
  | _, _, _, .destroy _ C, _, ρ => renHole C ρ

/-- Rename the value variables of a context. -/
def ren : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → (C : CCtxD16 T Γ' l' Γ l P) → {Δ : Ctx S} →
    (ρ : Ren Γ Δ) → CCtxD16 T (C.renCtx ρ) l' Δ l P
  | _, _, _, .hole, _, _ => .hole
  | _, _, _, .fst C, _, ρ => .fst (ren C ρ)
  | _, _, _, .snd C, _, ρ => .snd (ren C ρ)
  | _, _, _, .pairL C s, _, ρ => .pairL (ren C ρ) (s.ren ρ)
  | _, _, _, .pairR t C, _, ρ => .pairR (t.ren ρ) (ren C ρ)
  | _, _, _, .lam C, _, ρ => .lam (ren C ρ.lift)
  | _, _, _, .fixL C t, _, ρ => .fixL (ren C ρ) (t.ren ρ)
  | _, _, _, .fixR s C, _, ρ => .fixR (s.ren ρ) (ren C ρ)
  | _, _, _, .app C v, _, ρ => .app (ren C ρ) (v.ren ρ)
  | _, _, _, .let_ v C, _, ρ => .let_ (v.ren ρ) (ren C ρ.lift)
  | _, _, _, .op f v C, _, ρ => .op f (v.ren ρ) (ren C ρ.lift)
  | _, _, _, .letpair v C, _, ρ => .letpair (v.ren ρ) (ren C ρ.lift.lift)
  | _, _, _, .caseL v C r₂, _, ρ => .caseL (v.ren ρ) (ren C ρ.lift) (r₂.ren ρ.lift)
  | _, _, _, .caseR v r₁ C, _, ρ => .caseR (v.ren ρ) (r₁.ren ρ.lift) (ren C ρ.lift)
  | _, _, _, .sletL C u, _, ρ => .sletL (ren C ρ) (u.ren ρ)
  | _, _, _, .sletR t C, _, ρ => .sletR (t.ren ρ) (ren C ρ)
  | _, _, _, .observe A Q C, _, ρ => .observe A (Q.ren ρ.lift) (ren C ρ.lift)
  | _, _, _, .forkL P Q C r₂, _, ρ => .forkL (P.ren ρ) (Q.ren ρ) (ren C ρ) (r₂.ren ρ.lift)
  | _, _, _, .forkR P Q c C, _, ρ => .forkR (P.ren ρ) (Q.ren ρ) (c.ren ρ) (ren C ρ.lift)
  | _, _, _, .join v C, _, ρ => .join (v.ren ρ) (ren C ρ)
  | _, _, _, .detach v C, _, ρ => .detach (v.ren ρ) (ren C ρ)
  | _, _, _, .newlock R C, _, ρ => .newlock (R.ren ρ) (ren C ρ.lift)
  | _, _, _, .acquire v C, _, ρ => .acquire (v.ren ρ) (ren C ρ)
  | _, _, _, .release v C, _, ρ => .release (v.ren ρ) (ren C ρ)
  | _, _, _, .destroy v C, _, ρ => .destroy (v.ren ρ) (ren C ρ)

end CCtxD16

end Ref

end SSA
