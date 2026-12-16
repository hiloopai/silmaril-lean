module

public import Silmaril.SSA.Krishnaswami.Conc.CtxRen.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/CtxRen.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

namespace CCtx

variable {T : ThrModel I} {Γ' : Ctx S} {l' : S.LTy}

theorem proof_plug_ren : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → (C : CCtx T Γ' l' Γ l P) →
    (r : CTm T Γ' l' .reg) → {Δ : Ctx S} → (ρ : Ren Γ Δ) →
    (C.plug r).ren ρ = (C.ren ρ).plug (r.ren (C.renHole ρ))
  | _, _, _, .hole, _, _, _ => rfl
  | _, _, _, .fst C, r, _, ρ =>
      congrArg (fun x => CTm.fst x) (proof_plug_ren C r ρ)
  | _, _, _, .snd C, r, _, ρ =>
      congrArg (fun x => CTm.snd x) (proof_plug_ren C r ρ)
  | _, _, _, .pairL C s, r, _, ρ =>
      congrArg (fun x => CTm.pair x (s.ren ρ)) (proof_plug_ren C r ρ)
  | _, _, _, .pairR t C, r, _, ρ =>
      congrArg (fun x => CTm.pair (t.ren ρ) x) (proof_plug_ren C r ρ)
  | _, _, _, .lam C, r, _, ρ =>
      congrArg (fun x => CTm.lam x) (proof_plug_ren C r ρ.lift)
  | _, _, _, .fixL C t, r, _, ρ =>
      congrArg (fun x => CTm.fix x (t.ren ρ)) (proof_plug_ren C r ρ)
  | _, _, _, .fixR s C, r, _, ρ =>
      congrArg (fun x => CTm.fix (s.ren ρ) x) (proof_plug_ren C r ρ)
  | _, _, _, .app C v, r, _, ρ =>
      congrArg (fun x => CTm.app x (v.ren ρ)) (proof_plug_ren C r ρ)
  | _, _, _, .let_ v C, r, _, ρ =>
      congrArg (fun x => CTm.let_ (v.ren ρ) x) (proof_plug_ren C r ρ.lift)
  | _, _, _, .op f v C, r, _, ρ =>
      congrArg (fun x => CTm.op f (v.ren ρ) x) (proof_plug_ren C r ρ.lift)
  | _, _, _, .letpair v C, r, _, ρ =>
      congrArg (fun x => CTm.letpair (v.ren ρ) x) (proof_plug_ren C r ρ.lift.lift)
  | _, _, _, .caseL v C r₂, r, _, ρ =>
      congrArg (fun x => CTm.case (v.ren ρ) x (r₂.ren ρ.lift)) (proof_plug_ren C r ρ.lift)
  | _, _, _, .caseR v r₁ C, r, _, ρ =>
      congrArg (fun x => CTm.case (v.ren ρ) (r₁.ren ρ.lift) x) (proof_plug_ren C r ρ.lift)
  | _, _, _, .sletL C u, r, _, ρ =>
      congrArg (fun x => CTm.slet x (u.ren ρ)) (proof_plug_ren C r ρ)
  | _, _, _, .sletR t C, r, _, ρ =>
      congrArg (fun x => CTm.slet (t.ren ρ) x) (proof_plug_ren C r ρ)
  | _, _, _, .inhale A Q C, r, _, ρ =>
      congrArg (fun x => CTm.inhale A (Q.ren ρ.lift) x) (proof_plug_ren C r ρ.lift)
  | _, _, _, .exhale A Q C, r, _, ρ =>
      congrArg (fun x => CTm.exhale A (Q.ren ρ.lift) x) (proof_plug_ren C r ρ.lift)
  | _, _, _, .observe A Q C, r, _, ρ =>
      congrArg (fun x => CTm.observe A (Q.ren ρ.lift) x) (proof_plug_ren C r ρ.lift)
  | _, _, _, .new C, r, _, ρ =>
      congrArg (fun x => CTm.new x) (proof_plug_ren C r ρ.lift)
  | _, _, _, .forkL P Q C r₂, r, _, ρ =>
      congrArg (fun x => CTm.fork (P.ren ρ) (Q.ren ρ) x (r₂.ren ρ.lift)) (proof_plug_ren C r ρ)
  | _, _, _, .forkR P Q c C, r, _, ρ =>
      congrArg (fun x => CTm.fork (P.ren ρ) (Q.ren ρ) (c.ren ρ) x) (proof_plug_ren C r ρ.lift)
  | _, _, _, .join v C, r, _, ρ =>
      congrArg (fun x => CTm.join (v.ren ρ) x) (proof_plug_ren C r ρ)
  | _, _, _, .detach v C, r, _, ρ =>
      congrArg (fun x => CTm.detach (v.ren ρ) x) (proof_plug_ren C r ρ)
  | _, _, _, .newlock R C, r, _, ρ =>
      congrArg (fun x => CTm.newlock (R.ren ρ) x) (proof_plug_ren C r ρ.lift)
  | _, _, _, .acquire v C, r, _, ρ =>
      congrArg (fun x => CTm.acquire (v.ren ρ) x) (proof_plug_ren C r ρ)
  | _, _, _, .release v C, r, _, ρ =>
      congrArg (fun x => CTm.release (v.ren ρ) x) (proof_plug_ren C r ρ)
  | _, _, _, .destroy v C, r, _, ρ =>
      congrArg (fun x => CTm.destroy (v.ren ρ) x) (proof_plug_ren C r ρ)

end CCtx

end Ref

end SSA
