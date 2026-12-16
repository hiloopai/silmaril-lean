module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqPoolLaw.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqPoolGoals.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolLaw.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

/-- **The laws that hold by an effect** (equations.md 4.10), as one statement, with a field for
each law. -/
structure Graded.PoolRoLaws (T : ThrModelD16 I) (Es : EffSemD16 I) (𝓔 : Graded.CEffAlg T) : Prop where
  /-- `discard` -/
  discard : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty} {P : CAssnD16 T Γ}
    {Q : CAssnD16 T (A :: Γ)} {c : CTm9BA T Γ ξ (.arr A) .reg} {ε₀ : 𝓔.E Γ} (r : CTm9BA T Γ ξ l .reg),
    (Graded.CJudg.reg .tot (.arr A Q Fx.one) c P ε₀).Valid Es → 𝓔.pred .ro ε₀ →
    CValidReg9BA L (.slet (.lam r.wk) c) P → CValidReg9BA L r P →
    PoolEqAt9BA (.slet (.lam r.wk) c) r P
  /-- `duplicate` -/
  duplicate : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty}
      {P : CAssnD16 T Γ}
    {Q : CAssnD16 T (A :: Γ)} {c : CTm9BA T Γ ξ (.arr A) .reg} {ε₀ : 𝓔.E Γ}
    (r : CTm9BA T (A :: A :: Γ) ξ.c.c l .reg),
    (Graded.CJudg.reg .part (.arr A Q Fx.one) c P ε₀).Valid Es → 𝓔.pred .ro ε₀ →
    CValidReg9BA L (.slet (.lam (.slet (.lam r) c.wk)) c) P →
    CValidReg9BA L (.slet (.lam (r.subst₁ (.var .z))) c) P →
    PoolEqAt9BA (.slet (.lam (.slet (.lam r) c.wk)) c) (.slet (.lam (r.subst₁ (.var .z))) c) P
  /-- `commute-ro` -/
  commuteRo : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A B : S.Ty}
      {P : CAssnD16 T Γ}
    {Q₁ : CAssnD16 T (A :: Γ)} {Q₂ : CAssnD16 T (B :: Γ)} {c₁ : CTm9BA T Γ ξ (.arr A) .reg}
    {c₂ : CTm9BA T Γ ξ (.arr B) .reg} {ε₁ ε₂ : 𝓔.E Γ} (r : CTm9BA T (B :: A :: Γ) ξ.c.c l .reg),
    (Graded.CJudg.reg .part (.arr A Q₁ Fx.one) c₁ P ε₁).Valid Es → 𝓔.pred .ro ε₁ →
    (Graded.CJudg.reg .part (.arr B Q₂ Fx.one) c₂ P ε₂).Valid Es → 𝓔.pred .ro ε₂ →
    CValidReg9BA L (.slet (.lam (.slet (.lam r) c₂.wk)) c₁) P →
    CValidReg9BA L (.slet (.lam (.slet (.lam (r.ren MRen.swap9BA)) c₁.wk)) c₂) P →
    PoolEqAt9BA (.slet (.lam (.slet (.lam r) c₂.wk)) c₁)
      (.slet (.lam (.slet (.lam (r.ren MRen.swap9BA)) c₁.wk)) c₂) P

end Ref

end SSA
