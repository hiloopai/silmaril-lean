module

public import Silmaril.SSA.Krishnaswami.Conc.EqPoolLaw.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPoolLawPeak.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolLaw.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- **The laws that hold by an effect** (equations.md 4.10), as one statement, with a field for
each law. -/
structure PoolRoLawsRev (T : ThrModel I) (Es : EffSem I) (𝓔 : CEffAlgRev T) : Prop where
  /-- `discard` -/
  discard : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : CAssn T Γ}
    {Q : CAssn T (A :: Γ)} {c : CTm T Γ (.arr A) .reg} {ε₀ : 𝓔.E Γ} (r : CTm T Γ l .reg),
    (CJudgRev.reg .tot (.arr A Q Fx.one) c P ε₀).Valid Es → 𝓔.pred .ro ε₀ →
    CValidRegRev L (.slet (.lam r.wk) c) P → CValidRegRev L r P →
    PoolEqAt (.slet (.lam r.wk) c) r P
  /-- `duplicate` -/
  duplicate : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : CAssn T Γ}
    {Q : CAssn T (A :: Γ)} {c : CTm T Γ (.arr A) .reg} {ε₀ : 𝓔.E Γ}
    (r : CTm T (A :: A :: Γ) l .reg),
    (CJudgRev.reg .part (.arr A Q Fx.one) c P ε₀).Valid Es → 𝓔.pred .ro ε₀ →
    CValidRegRev L (.slet (.lam (.slet (.lam r) c.wk)) c) P →
    CValidRegRev L (.slet (.lam (r.subst₁ (.var .z))) c) P →
    PoolEqAt (.slet (.lam (.slet (.lam r) c.wk)) c) (.slet (.lam (r.subst₁ (.var .z))) c) P
  /-- `commute-ro` -/
  commuteRo : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A B : S.Ty} {P : CAssn T Γ}
    {Q₁ : CAssn T (A :: Γ)} {Q₂ : CAssn T (B :: Γ)} {c₁ : CTm T Γ (.arr A) .reg}
    {c₂ : CTm T Γ (.arr B) .reg} {ε₁ ε₂ : 𝓔.E Γ} (r : CTm T (B :: A :: Γ) l .reg),
    (CJudgRev.reg .part (.arr A Q₁ Fx.one) c₁ P ε₁).Valid Es → 𝓔.pred .ro ε₁ →
    (CJudgRev.reg .part (.arr B Q₂ Fx.one) c₂ P ε₂).Valid Es → 𝓔.pred .ro ε₂ →
    CValidRegRev L (.slet (.lam (.slet (.lam r) c₂.wk)) c₁) P →
    CValidRegRev L (.slet (.lam (.slet (.lam (r.ren Ren.swap)) c₁.wk)) c₂) P →
    PoolEqAt (.slet (.lam (.slet (.lam r) c₂.wk)) c₁)
      (.slet (.lam (.slet (.lam (r.ren Ren.swap)) c₁.wk)) c₂) P

variable {T : ThrModel I}

/-- (P7) at the postcondition of pools, as a statement: thread trees that are equal at a type make
pools that show the same. -/
def PoolBridgeTRev (T : ThrModel I) : Prop :=
  ∀ {X : Type} [Nominal 𝔸 X] {D : Finset 𝔸} {c c' : T.Tr X} {p : Part 𝔸 W T.Fml},
    I.Mt.TEqRev T.sem (fun _ => Set.univ) (fun _ => ∅) D c c' p → Pool.EquivRev I.Mt T.sem D c c' p

/-- The bridge for trees of the model is an instance of (P7): trees of the model that agree along
frames are equal at a type as thread trees. -/
theorem PoolBridgeRev.of_teq (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (h : PoolBridgeTRev T) : PoolBridgeRev T :=
  fun hp hc hc' hs hs' hag =>
    h (Machine.TEqRev.thrF (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) hW1 hp hc hc' hs hs'
      hag)

end Ref

end SSA
