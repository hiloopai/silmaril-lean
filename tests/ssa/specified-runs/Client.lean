module

import Silmaril.SSA.SpecifiedRuns.Thms

/-! Direct typing with segment effects and Neel Krishnaswami’s lifted operation specifications. -/

namespace SSA.Specified.Ref

open _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hS : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (ha : 𝓔.ActValid)
  (hx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ},
    Ax L r r' P → CValidReg L r P → CValidReg L r' P → TEqAt L r r' P)
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l}

include hE hI hW hL hS ha hx

-- The left typing need not originally have the read-only predicate.
-- Transfer it by an inner equation, then use it with arbitrary assertions.
example {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε₀ ε : 𝓔.E Γ}
    (h₀ : CDer Sg.lift 𝓔 Ax (.reg .part L r P ε₀))
    (he : CDer Sg.lift 𝓔 Ax (.eqReg false L r r' P)) (h₁ : CDer Sg.lift 𝓔 Ax (.reg .part L r' P ε))
    (hro : 𝓔.pred .ro ε) (F' F : CAssn T Γ) (δ : 𝓔.E Γ) :
    (scRuns T).ValidReg (((L.and F').star F).seq (𝓔.fx δ)) r ((P.and F').star F) := by
  have h := CDer.roInv .part (CDer.eqEffectReg .part h₀ he h₁) hro F' F δ
  exact (SpecifiedRuns.typing_std hE hI hW hL hS ha hx (by trivial) (cDer_iff_on.mp h)).1

-- The continuation uses the rest of an exchange, which can differ from F.wk.
-- No hypothesis enables .conseq. At total mode we can forget down to runs.
example {R : Bool → SSA.Ref.CRuleD16 → Prop} (hc : R false .opFresh)
    {f : S.EOp} (hf : Sg.fresh f) (v : Tm S .pure ξ.ctx (S.esrc f))
    (e : Tm S .pure Γ (Sg.sp f).G) {F : CAssn T Γ} {G : CAssn T (S.etrg f :: Γ)}
    (hG : F.wk.Entails G) {r : CTm T (S.etrg f :: Γ) ξ.c l .reg} {ε : 𝓔.E Γ}
    (hr : CDerOn Sg.lift 𝓔 Ax R (.reg .tot L.wk r
      (((liftA T ((Sg.sp f).postAt v.lg e)).star G).and Assn.fresh) (𝓔.wk ε))) :
    (scRuns T).ValidReg L (.op f v r) ((liftA T ((Sg.sp f).preAt v.lg e)).star F) := by
  have hop := CDerOn.opFresh (Sg := Sg.lift) (F := F) (F' := G)
    hc .tot (Sg.sp f).liftAnn v e hf (fun _ => trivial)
    (((Sg.sp f).lift_exch_iff _ _ _ _ _).2 hG) hr
  have ht := SpecifiedRuns.typing_std hE hI hW hL hS ha hx (by trivial) hop
  exact (scRunsSafety hE hI hW hL hS).forgetReg ht.1

-- The effect changes through an inner equation, even with the full rule set.
example {t t' : CTm T Γ ξ l (.lab k)} {M₀ M : LTyR T.parts Γ k}
    (h₀ : CDer Sg.lift 𝓔 Ax (.lab .part L t M₀)) (hm : M₀.set Fx.none = M.set Fx.none)
    (he : CDer Sg.lift 𝓔 Ax (.eqLab false L t t' M))
    (h₁ : CDer Sg.lift 𝓔 Ax (.lab .part L t' M)) :
    (scRuns T).ValidLab L t M ∧ CEffLab (EffSem.std hE hI hW hL) L t M := by
  have h := CDer.eqEffectLab .part h₀ hm he h₁
  exact SpecifiedRuns.typing_std hE hI hW hL hS ha hx (by trivial) (cDer_iff_on.mp h)

end SSA.Specified.Ref
