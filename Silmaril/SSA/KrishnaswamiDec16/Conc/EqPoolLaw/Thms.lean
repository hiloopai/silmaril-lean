module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPoolLaw.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolLawGhost.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolLaw.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

/-- **The laws that hold by an effect** (equations.md 4.10), as one statement, with a field for
each law. -/
structure PoolRoLawsD16 (T : ThrModelD16 I) (Es : EffSemD16 I) (𝓔 : CEffAlgD16 T) : Prop where
  /-- `discard` -/
  discard : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty} {P : CAssnD16 T Γ}
    {Q : CAssnD16 T (A :: Γ)} {c : CTmD16 T Γ (.arr A) .reg} {ε₀ : 𝓔.E Γ} (r : CTmD16 T Γ l .reg),
    (CJudgD16.reg .tot (.arr A Q Fx.one) c P ε₀).Valid Es → 𝓔.pred .ro ε₀ →
    CValidRegD16 L (.slet (.lam r.wk) c) P → CValidRegD16 L r P →
    PoolEqAtD16 (.slet (.lam r.wk) c) r P
  /-- `duplicate` -/
  duplicate : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A : S.Ty} {P : CAssnD16 T Γ}
    {Q : CAssnD16 T (A :: Γ)} {c : CTmD16 T Γ (.arr A) .reg} {ε₀ : 𝓔.E Γ}
    (r : CTmD16 T (A :: A :: Γ) l .reg),
    (CJudgD16.reg .part (.arr A Q Fx.one) c P ε₀).Valid Es → 𝓔.pred .ro ε₀ →
    CValidRegD16 L (.slet (.lam (.slet (.lam r) c.wk)) c) P →
    CValidRegD16 L (.slet (.lam (r.subst₁ (.var .z))) c) P →
    PoolEqAtD16 (.slet (.lam (.slet (.lam r) c.wk)) c) (.slet (.lam (r.subst₁ (.var .z))) c) P
  /-- `commute-ro` -/
  commuteRo : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {A B : S.Ty} {P : CAssnD16 T Γ}
    {Q₁ : CAssnD16 T (A :: Γ)} {Q₂ : CAssnD16 T (B :: Γ)} {c₁ : CTmD16 T Γ (.arr A) .reg}
    {c₂ : CTmD16 T Γ (.arr B) .reg} {ε₁ ε₂ : 𝓔.E Γ} (r : CTmD16 T (B :: A :: Γ) l .reg),
    (CJudgD16.reg .part (.arr A Q₁ Fx.one) c₁ P ε₁).Valid Es → 𝓔.pred .ro ε₁ →
    (CJudgD16.reg .part (.arr B Q₂ Fx.one) c₂ P ε₂).Valid Es → 𝓔.pred .ro ε₂ →
    CValidRegD16 L (.slet (.lam (.slet (.lam r) c₂.wk)) c₁) P →
    CValidRegD16 L (.slet (.lam (.slet (.lam (r.ren Ren.swap)) c₁.wk)) c₂) P →
    PoolEqAtD16 (.slet (.lam (.slet (.lam r) c₂.wk)) c₁)
      (.slet (.lam (.slet (.lam (r.ren Ren.swap)) c₁.wk)) c₂) P

variable {T : ThrModelD16 I}

/-- (P7) at the postcondition of pools, as a statement: thread trees that are equal at a type make
pools that show the same. -/
def PoolBridgeTD16 (T : ThrModelD16 I) : Prop :=
  ∀ {X : Type} [Nominal 𝔸 X] {D : Finset 𝔸} {c c' : T.Tr X} {p : Part 𝔸 W T.Fml},
    I.Mt.TEqRev T.sem (fun _ => Set.univ) (fun _ => ∅) D c c' p → Pool.EquivRev I.Mt T.sem D c c' p

end Ref

end SSA
