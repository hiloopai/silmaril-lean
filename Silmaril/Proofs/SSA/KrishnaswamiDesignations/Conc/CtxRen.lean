module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.CtxRen.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/CtxRen.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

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

theorem proof_plug_ren : {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} →
    (C : CCtx T Γ' ξ' l' Γ ξ l P) →
    (r : CTm T Γ' ξ' l' .reg) → {Δ : Ctx S} → {ζ : Comp Δ} → (ρ : MRen ξ ζ) →
    (C.plug r).ren ρ = (C.ren ρ).plug (r.ren (C.renHole ρ))
  | _, _, _, _, .hole, _, _, _, _ => rfl
  | _, _, _, _, .fst C, r, _, _, ρ =>
      congrArg (fun x => CTm.fst x) (proof_plug_ren C r ρ)
  | _, _, _, _, .snd C, r, _, _, ρ =>
      congrArg (fun x => CTm.snd x) (proof_plug_ren C r ρ)
  | _, _, _, _, .pairL C s, r, _, _, ρ =>
      congrArg (fun x => CTm.pair x (s.ren ρ)) (proof_plug_ren C r ρ)
  | _, _, _, _, .pairR t C, r, _, _, ρ =>
      congrArg (fun x => CTm.pair (t.ren ρ) x) (proof_plug_ren C r ρ)
  | _, _, _, _, .lam C, r, _, _, ρ =>
      congrArg (fun x => CTm.lam x) (proof_plug_ren C r ρ.liftC)
  | _, _, _, _, .fixL C t, r, _, _, ρ =>
      congrArg (fun x => CTm.fix x (t.ren ρ)) (proof_plug_ren C r ρ)
  | _, _, _, _, .fixR s C, r, _, _, ρ =>
      congrArg (fun x => CTm.fix (s.ren ρ) x) (proof_plug_ren C r ρ)
  | _, _, _, _, .app C v, r, _, _, ρ =>
      congrArg (fun x => CTm.app x (v.ren ρ.val)) (proof_plug_ren C r ρ)
  | _, _, _, _, .let_ v C, r, _, _, ρ =>
      congrArg (fun x => CTm.let_ (v.ren ρ.val) x) (proof_plug_ren C r ρ.liftC)
  | _, _, _, _, .op f v C, r, _, _, ρ =>
      congrArg (fun x => CTm.op f (v.ren ρ.val) x) (proof_plug_ren C r ρ.liftC)
  | _, _, _, _, .letpair v C, r, _, _, ρ =>
      congrArg (fun x => CTm.letpair (v.ren ρ.val) x) (proof_plug_ren C r ρ.liftC.liftC)
  | _, _, _, _, .caseL v C r₂, r, _, _, ρ =>
      congrArg (fun x => CTm.case (v.ren ρ.val) x (r₂.ren ρ.liftC)) (proof_plug_ren C r ρ.liftC)
  | _, _, _, _, .caseR v r₁ C, r, _, _, ρ =>
      congrArg (fun x => CTm.case (v.ren ρ.val) (r₁.ren ρ.liftC) x) (proof_plug_ren C r ρ.liftC)
  | _, _, _, _, .sletL C u, r, _, _, ρ =>
      congrArg (fun x => CTm.slet x (u.ren ρ)) (proof_plug_ren C r ρ)
  | _, _, _, _, .sletR t C, r, _, _, ρ =>
      congrArg (fun x => CTm.slet (t.ren ρ) x) (proof_plug_ren C r ρ)
  | _, _, _, _, .observe A Q C, r, _, _, ρ =>
      congrArg (fun x => CTm.observe A (Q.ren ρ.all.lift) x) (proof_plug_ren C r ρ.liftG)
  | _, _, _, _, .forkL P Q C r₂, r, _, _, ρ =>
      congrArg (fun x => CTm.fork (P.ren ρ.all) (Q.ren ρ.all) x (r₂.ren ρ.liftC)) (proof_plug_ren C r ρ)
  | _, _, _, _, .forkR P Q c C, r, _, _, ρ =>
      congrArg (fun x => CTm.fork (P.ren ρ.all) (Q.ren ρ.all) (c.ren ρ) x) (proof_plug_ren C r ρ.liftC)
  | _, _, _, _, .join v C, r, _, _, ρ =>
      congrArg (fun x => CTm.join (v.ren ρ.val) x) (proof_plug_ren C r ρ)
  | _, _, _, _, .detach v C, r, _, _, ρ =>
      congrArg (fun x => CTm.detach (v.ren ρ.val) x) (proof_plug_ren C r ρ)
  | _, _, _, _, .newlock R C, r, _, _, ρ =>
      congrArg (fun x => CTm.newlock (R.ren ρ.all) x) (proof_plug_ren C r ρ.liftC)
  | _, _, _, _, .acquire v C, r, _, _, ρ =>
      congrArg (fun x => CTm.acquire (v.ren ρ.val) x) (proof_plug_ren C r ρ)
  | _, _, _, _, .release v C, r, _, _, ρ =>
      congrArg (fun x => CTm.release (v.ren ρ.val) x) (proof_plug_ren C r ρ)
  | _, _, _, _, .destroy v C, r, _, _, ρ =>
      congrArg (fun x => CTm.destroy (v.ren ρ.val) x) (proof_plug_ren C r ρ)

end CCtx

end Ref

end SSA.Designated
