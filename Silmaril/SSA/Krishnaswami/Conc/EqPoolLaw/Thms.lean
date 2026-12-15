module

public import Silmaril.SSA.Krishnaswami.Conc.EqPoolLawPeak.Thms
public import Silmaril.SSA.Krishnaswami.Thread.TEqLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolLaw.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The laws that are not laws of threads, for pools: the statements
(notes/concurrent/theorems.md (L1), (L3); (D12))

* `PoolRoLaws T Es 𝓔`: the three laws that hold by an effect, `discard`, `duplicate` and `commute-ro`,
  as one statement.  The premise of such a law is that the read-only region is valid at its type
  and effect, with the predicates `Es` (`CJudg.Valid`): the laws are asked of what the typing
  means, as `EqSem.Sat` asks them.  It holds with the predicates of effects of the model:
  `poolRoLaws` (`Conc/EqPoolRoCutLaw.lean`).
* `PoolBridgeT`, `PoolBridge.of_teq`: (P7) at the postcondition of pools, as a statement: thread
  trees that are equal at a type make pools that show the same.  The bridge for trees of the model
  (`PoolBridge`, which holds: `poolBridge`) is an instance of it.  No law for pools uses it.

The laws themselves are in `Conc/EqPoolLawGhost.lean`, `EqPoolLawComm.lean`, `EqPoolLawPeak.lean` (the
fifteen laws of the ghost operations, by the bridge) and `Conc/EqPoolRoCut.lean` (the three laws by
an effect); `Conc/EqPoolRoCutLaw.lean` puts them together (`hIn_ofPool`, `sat_ofPool_inner`,
`sat_ofPool_of_thr`).
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- **The laws that hold by an effect** (equations.md 4.10), as one statement, with a field for
each law. -/
structure PoolRoLaws (T : ThrModel I) (Es : EffSem I) (𝓔 : CEffAlg T) : Prop where
  /-- `discard` -/
  discard : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : CAssn T Γ}
    {Q : CAssn T (A :: Γ)} {c : CTm T Γ (.arr A) .reg} {ε₀ : 𝓔.E Γ} (r : CTm T Γ l .reg),
    (CJudg.reg .tot (.arr A Q Fx.one) c P ε₀).Valid Es → 𝓔.pred .ro ε₀ →
    CValidReg L (.slet (.lam r.wk) c) P → CValidReg L r P →
    PoolEqAt (.slet (.lam r.wk) c) r P
  /-- `duplicate` -/
  duplicate : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : CAssn T Γ}
    {Q : CAssn T (A :: Γ)} {c : CTm T Γ (.arr A) .reg} {ε₀ : 𝓔.E Γ}
    (r : CTm T (A :: A :: Γ) l .reg),
    (CJudg.reg .part (.arr A Q Fx.one) c P ε₀).Valid Es → 𝓔.pred .ro ε₀ →
    CValidReg L (.slet (.lam (.slet (.lam r) c.wk)) c) P →
    CValidReg L (.slet (.lam (r.subst₁ (.var .z))) c) P →
    PoolEqAt (.slet (.lam (.slet (.lam r) c.wk)) c) (.slet (.lam (r.subst₁ (.var .z))) c) P
  /-- `commute-ro` -/
  commuteRo : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A B : S.Ty} {P : CAssn T Γ}
    {Q₁ : CAssn T (A :: Γ)} {Q₂ : CAssn T (B :: Γ)} {c₁ : CTm T Γ (.arr A) .reg}
    {c₂ : CTm T Γ (.arr B) .reg} {ε₁ ε₂ : 𝓔.E Γ} (r : CTm T (B :: A :: Γ) l .reg),
    (CJudg.reg .part (.arr A Q₁ Fx.one) c₁ P ε₁).Valid Es → 𝓔.pred .ro ε₁ →
    (CJudg.reg .part (.arr B Q₂ Fx.one) c₂ P ε₂).Valid Es → 𝓔.pred .ro ε₂ →
    CValidReg L (.slet (.lam (.slet (.lam r) c₂.wk)) c₁) P →
    CValidReg L (.slet (.lam (.slet (.lam (r.ren Ren.swap)) c₁.wk)) c₂) P →
    PoolEqAt (.slet (.lam (.slet (.lam r) c₂.wk)) c₁)
      (.slet (.lam (.slet (.lam (r.ren Ren.swap)) c₁.wk)) c₂) P

variable {T : ThrModel I}

/-- (P7) at the postcondition of pools, as a statement: thread trees that are equal at a type make
pools that show the same. -/
def PoolBridgeT (T : ThrModel I) : Prop :=
  ∀ {X : Type} [Nominal 𝔸 X] {D : Finset 𝔸} {c c' : T.Tr X} {p : Part 𝔸 W T.Fml},
    I.Mt.TEq T.sem (fun _ => Set.univ) (fun _ => ∅) D c c' p → Pool.Equiv I.Mt T.sem D c c' p

/-- The bridge for trees of the model is an instance of (P7): trees of the model that agree along
frames are equal at a type as thread trees. -/
theorem PoolBridge.of_teq (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (h : PoolBridgeT T) : PoolBridge T :=
  fun hp hc hc' hs hs' hag =>
    h (Machine.TEq.thrF (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) hW1 hp hc hc' hs hs'
      hag)

end Ref

end SSA
