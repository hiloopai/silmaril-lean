module

public import Silmaril.SSA.Krishnaswami9BA.Conc.CtxRen.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/CtxRen.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

namespace CCtx9BA

variable {T : ThrModelD16 I} {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy}

theorem proof_plug_ren : {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} →
    (C : CCtx9BA T Γ' ξ' l' Γ ξ l P) →
    (r : CTm9BA T Γ' ξ' l' .reg) → {Δ : Ctx S} → {ζ : Comp Δ} → (ρ : MRen ξ ζ) →
    (C.plug r).ren ρ = (C.ren ρ).plug (r.ren (C.renHole ρ))
  | _, _, _, _, .hole, _, _, _, _ => rfl
  | _, _, _, _, .fst C, r, _, _, ρ =>
      congrArg (fun x => CTm9BA.fst x) (proof_plug_ren C r ρ)
  | _, _, _, _, .snd C, r, _, _, ρ =>
      congrArg (fun x => CTm9BA.snd x) (proof_plug_ren C r ρ)
  | _, _, _, _, .pairL C s, r, _, _, ρ =>
      congrArg (fun x => CTm9BA.pair x (s.ren ρ)) (proof_plug_ren C r ρ)
  | _, _, _, _, .pairR t C, r, _, _, ρ =>
      congrArg (fun x => CTm9BA.pair (t.ren ρ) x) (proof_plug_ren C r ρ)
  | _, _, _, _, .lam C, r, _, _, ρ =>
      congrArg (fun x => CTm9BA.lam x) (proof_plug_ren C r ρ.liftC)
  | _, _, _, _, .fixL C t, r, _, _, ρ =>
      congrArg (fun x => CTm9BA.fix x (t.ren ρ)) (proof_plug_ren C r ρ)
  | _, _, _, _, .fixR s C, r, _, _, ρ =>
      congrArg (fun x => CTm9BA.fix (s.ren ρ) x) (proof_plug_ren C r ρ)
  | _, _, _, _, .app C v, r, _, _, ρ =>
      congrArg (fun x => CTm9BA.app x (v.ren ρ.val)) (proof_plug_ren C r ρ)
  | _, _, _, _, .let_ v C, r, _, _, ρ =>
      congrArg (fun x => CTm9BA.let_ (v.ren ρ.val) x) (proof_plug_ren C r ρ.liftC)
  | _, _, _, _, .op f v C, r, _, _, ρ =>
      congrArg (fun x => CTm9BA.op f (v.ren ρ.val) x) (proof_plug_ren C r ρ.liftC)
  | _, _, _, _, .letpair v C, r, _, _, ρ =>
      congrArg (fun x => CTm9BA.letpair (v.ren ρ.val) x) (proof_plug_ren C r ρ.liftC.liftC)
  | _, _, _, _, .caseL v C r₂, r, _, _, ρ =>
      congrArg (fun x => CTm9BA.case (v.ren ρ.val) x (r₂.ren ρ.liftC)) (proof_plug_ren C r ρ.liftC)
  | _, _, _, _, .caseR v r₁ C, r, _, _, ρ =>
      congrArg (fun x => CTm9BA.case (v.ren ρ.val) (r₁.ren ρ.liftC) x) (proof_plug_ren C r ρ.liftC)
  | _, _, _, _, .sletL C u, r, _, _, ρ =>
      congrArg (fun x => CTm9BA.slet x (u.ren ρ)) (proof_plug_ren C r ρ)
  | _, _, _, _, .sletR t C, r, _, _, ρ =>
      congrArg (fun x => CTm9BA.slet (t.ren ρ) x) (proof_plug_ren C r ρ)
  | _, _, _, _, .observe A Q C, r, _, _, ρ =>
      congrArg (fun x => CTm9BA.observe A (Q.ren ρ.all.lift) x) (proof_plug_ren C r ρ.liftG)
  | _, _, _, _, .forkL P Q C r₂, r, _, _, ρ =>
      congrArg (fun x => CTm9BA.fork (P.ren ρ.all) (Q.ren ρ.all) x (r₂.ren ρ.liftC)) (proof_plug_ren C r ρ)
  | _, _, _, _, .forkR P Q c C, r, _, _, ρ =>
      congrArg (fun x => CTm9BA.fork (P.ren ρ.all) (Q.ren ρ.all) (c.ren ρ) x) (proof_plug_ren C r ρ.liftC)
  | _, _, _, _, .join v C, r, _, _, ρ =>
      congrArg (fun x => CTm9BA.join (v.ren ρ.val) x) (proof_plug_ren C r ρ)
  | _, _, _, _, .detach v C, r, _, _, ρ =>
      congrArg (fun x => CTm9BA.detach (v.ren ρ.val) x) (proof_plug_ren C r ρ)
  | _, _, _, _, .newlock R C, r, _, _, ρ =>
      congrArg (fun x => CTm9BA.newlock (R.ren ρ.all) x) (proof_plug_ren C r ρ.liftC)
  | _, _, _, _, .acquire v C, r, _, _, ρ =>
      congrArg (fun x => CTm9BA.acquire (v.ren ρ.val) x) (proof_plug_ren C r ρ)
  | _, _, _, _, .release v C, r, _, _, ρ =>
      congrArg (fun x => CTm9BA.release (v.ren ρ.val) x) (proof_plug_ren C r ρ)
  | _, _, _, _, .destroy v C, r, _, _, ρ =>
      congrArg (fun x => CTm9BA.destroy (v.ren ρ.val) x) (proof_plug_ren C r ρ)

end CCtx9BA

end Ref

end SSA
