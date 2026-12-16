module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.CtxRen.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/CtxRen.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

namespace CCtxD16

variable {T : ThrModelD16 I} {Γ' : Ctx S} {l' : S.LTy}

theorem proof_plug_ren : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → (C : CCtxD16 T Γ' l' Γ l P) →
    (r : CTmD16 T Γ' l' .reg) → {Δ : Ctx S} → (ρ : Ren Γ Δ) →
    (C.plug r).ren ρ = (C.ren ρ).plug (r.ren (C.renHole ρ))
  | _, _, _, .hole, _, _, _ => rfl
  | _, _, _, .fst C, r, _, ρ =>
      congrArg (fun x => CTmD16.fst x) (proof_plug_ren C r ρ)
  | _, _, _, .snd C, r, _, ρ =>
      congrArg (fun x => CTmD16.snd x) (proof_plug_ren C r ρ)
  | _, _, _, .pairL C s, r, _, ρ =>
      congrArg (fun x => CTmD16.pair x (s.ren ρ)) (proof_plug_ren C r ρ)
  | _, _, _, .pairR t C, r, _, ρ =>
      congrArg (fun x => CTmD16.pair (t.ren ρ) x) (proof_plug_ren C r ρ)
  | _, _, _, .lam C, r, _, ρ =>
      congrArg (fun x => CTmD16.lam x) (proof_plug_ren C r ρ.lift)
  | _, _, _, .fixL C t, r, _, ρ =>
      congrArg (fun x => CTmD16.fix x (t.ren ρ)) (proof_plug_ren C r ρ)
  | _, _, _, .fixR s C, r, _, ρ =>
      congrArg (fun x => CTmD16.fix (s.ren ρ) x) (proof_plug_ren C r ρ)
  | _, _, _, .app C v, r, _, ρ =>
      congrArg (fun x => CTmD16.app x (v.ren ρ)) (proof_plug_ren C r ρ)
  | _, _, _, .let_ v C, r, _, ρ =>
      congrArg (fun x => CTmD16.let_ (v.ren ρ) x) (proof_plug_ren C r ρ.lift)
  | _, _, _, .op f v C, r, _, ρ =>
      congrArg (fun x => CTmD16.op f (v.ren ρ) x) (proof_plug_ren C r ρ.lift)
  | _, _, _, .letpair v C, r, _, ρ =>
      congrArg (fun x => CTmD16.letpair (v.ren ρ) x) (proof_plug_ren C r ρ.lift.lift)
  | _, _, _, .caseL v C r₂, r, _, ρ =>
      congrArg (fun x => CTmD16.case (v.ren ρ) x (r₂.ren ρ.lift)) (proof_plug_ren C r ρ.lift)
  | _, _, _, .caseR v r₁ C, r, _, ρ =>
      congrArg (fun x => CTmD16.case (v.ren ρ) (r₁.ren ρ.lift) x) (proof_plug_ren C r ρ.lift)
  | _, _, _, .sletL C u, r, _, ρ =>
      congrArg (fun x => CTmD16.slet x (u.ren ρ)) (proof_plug_ren C r ρ)
  | _, _, _, .sletR t C, r, _, ρ =>
      congrArg (fun x => CTmD16.slet (t.ren ρ) x) (proof_plug_ren C r ρ)
  | _, _, _, .observe A Q C, r, _, ρ =>
      congrArg (fun x => CTmD16.observe A (Q.ren ρ.lift) x) (proof_plug_ren C r ρ.lift)
  | _, _, _, .forkL P Q C r₂, r, _, ρ =>
      congrArg (fun x => CTmD16.fork (P.ren ρ) (Q.ren ρ) x (r₂.ren ρ.lift)) (proof_plug_ren C r ρ)
  | _, _, _, .forkR P Q c C, r, _, ρ =>
      congrArg (fun x => CTmD16.fork (P.ren ρ) (Q.ren ρ) (c.ren ρ) x) (proof_plug_ren C r ρ.lift)
  | _, _, _, .join v C, r, _, ρ =>
      congrArg (fun x => CTmD16.join (v.ren ρ) x) (proof_plug_ren C r ρ)
  | _, _, _, .detach v C, r, _, ρ =>
      congrArg (fun x => CTmD16.detach (v.ren ρ) x) (proof_plug_ren C r ρ)
  | _, _, _, .newlock R C, r, _, ρ =>
      congrArg (fun x => CTmD16.newlock (R.ren ρ) x) (proof_plug_ren C r ρ.lift)
  | _, _, _, .acquire v C, r, _, ρ =>
      congrArg (fun x => CTmD16.acquire (v.ren ρ) x) (proof_plug_ren C r ρ)
  | _, _, _, .release v C, r, _, ρ =>
      congrArg (fun x => CTmD16.release (v.ren ρ) x) (proof_plug_ren C r ρ)
  | _, _, _, .destroy v C, r, _, ρ =>
      congrArg (fun x => CTmD16.destroy (v.ren ρ) x) (proof_plug_ren C r ρ)

end CCtxD16

end Ref

end SSA
