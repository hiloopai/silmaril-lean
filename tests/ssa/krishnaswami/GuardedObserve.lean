module

import Silmaril.SSA.KrishnaswamiGuarded.Conc.Sound.Thms

/-! Neel Krishnaswami's guarded rule followed by soundness with typing-side effect equality off. -/

namespace SSA.Guarded.Ref

open Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation} {Sg : Specs I.toInterpretation}
  {𝓔 : CEffAlg T} {Ax : CAx T} {Es : SC.EffSem I}

example (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) (hS : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hG : SC.EffGens Es Sg 𝓔)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
    {P : Assn I.toInterpretation (A :: Γ)} {F : CAssn T Γ}
    {r : CTm T (A :: Γ) ξ.g l .reg} {ε : 𝓔.E Γ} (e : Tm S .pure Γ A)
    (hf : ∀ γ, (((liftA T (P.subst e)).star F).sat γ).Nonempty → (P.fam γ).Functional)
    (ho : ∀ γ, (((liftA T (P.subst e)).star F).sat γ).Nonempty → I.Observable A (P.fam γ))
    (hk : CDerOn Sg 𝓔 Ax (fun _ => SSA.Ref.CRuleD16.NoEqEffect)
      (.reg .part L.wk r (((liftA T (P.subst e)).star F).wk.and (Assn.eqTop e)) (𝓔.wk ε))) :
    CJudg.Valid Es (.reg .part L (.observe A P r) ((liftA T (P.subst e)).star F)
      (𝓔.seq 𝓔.observe ε) : CJudg T 𝓔) :=
  CDerOn.valid hE hI hW hL hS hG (fun h => h.1 rfl) (fun h => h.2 rfl)
    (CDerOn.observe (by constructor <;> intro h <;> cases h) .part e hf ho hk)

end SSA.Guarded.Ref
