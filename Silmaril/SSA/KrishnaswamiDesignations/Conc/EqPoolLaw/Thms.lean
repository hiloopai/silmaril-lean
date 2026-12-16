module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqPoolLaw.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqPoolLawGhost.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolLaw.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

/-- **The laws that hold by an effect** (equations.md 4.10), as one statement, with a field for
each law. -/
structure PoolRoLaws (T : ThrModel I.toInterpretation 𝒩) (Es : EffSem I) (𝓔 : CEffAlg T) :
    Prop where
  /-- `discard` -/
  discard : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : CAssn T Γ}
    {Q : CAssn T (A :: Γ)} {c : CTm T Γ ξ (.arr A) .reg} {ε₀ : 𝓔.E Γ} (r : CTm T Γ ξ l .reg),
    (CJudg.reg .tot (.arr A Q Fx.one) c P ε₀).Valid Es → 𝓔.pred .ro ε₀ →
    CValidReg L (.slet (.lam r.wk) c) P → CValidReg L r P →
    PoolEqAt (.slet (.lam r.wk) c) r P
  /-- `duplicate` -/
  duplicate : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
      {P : CAssn T Γ}
    {Q : CAssn T (A :: Γ)} {c : CTm T Γ ξ (.arr A) .reg} {ε₀ : 𝓔.E Γ}
    (r : CTm T (A :: A :: Γ) ξ.c.c l .reg),
    (CJudg.reg .part (.arr A Q Fx.one) c P ε₀).Valid Es → 𝓔.pred .ro ε₀ →
    CValidReg L (.slet (.lam (.slet (.lam r) c.wk)) c) P →
    CValidReg L (.slet (.lam (r.subst₁ (.var .z))) c) P →
    PoolEqAt (.slet (.lam (.slet (.lam r) c.wk)) c) (.slet (.lam (r.subst₁ (.var .z))) c) P
  /-- `commute-ro` -/
  commuteRo : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {A B : S.Ty}
      {P : CAssn T Γ}
    {Q₁ : CAssn T (A :: Γ)} {Q₂ : CAssn T (B :: Γ)} {c₁ : CTm T Γ ξ (.arr A) .reg}
    {c₂ : CTm T Γ ξ (.arr B) .reg} {ε₁ ε₂ : 𝓔.E Γ} (r : CTm T (B :: A :: Γ) ξ.c.c l .reg),
    (CJudg.reg .part (.arr A Q₁ Fx.one) c₁ P ε₁).Valid Es → 𝓔.pred .ro ε₁ →
    (CJudg.reg .part (.arr B Q₂ Fx.one) c₂ P ε₂).Valid Es → 𝓔.pred .ro ε₂ →
    CValidReg L (.slet (.lam (.slet (.lam r) c₂.wk)) c₁) P →
    CValidReg L (.slet (.lam (.slet (.lam (r.ren MRen.swap9BA)) c₁.wk)) c₂) P →
    PoolEqAt (.slet (.lam (.slet (.lam r) c₂.wk)) c₁)
      (.slet (.lam (.slet (.lam (r.ren MRen.swap9BA)) c₁.wk)) c₂) P

variable {T : ThrModel I.toInterpretation 𝒩}

/-- (P7) at the postcondition of pools, as a statement: thread trees that are equal at a type make
pools that show the same. -/
def PoolBridgeT (T : ThrModel I.toInterpretation 𝒩) : Prop :=
  ∀ {X : Type} [Nominal 𝔸 X] {D : Finset 𝔸} {c c' : T.Tr X} {p : Part 𝔸 W T.Fml},
    I.Mt.TEqRev T.sem (fun _ => Set.univ) (fun _ => ∅) D c c' p → Pool.EquivRev I.Mt T.sem D c c' p

end Ref

end SSA.Designated
