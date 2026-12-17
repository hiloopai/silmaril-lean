module

public import Silmaril.SSA.KrishnaswamiPoolRunsLaw.Conc.EqPoolRunsLaw.Defs
import Silmaril.Proofs.SSA.KrishnaswamiPoolRunsLaw.Conc.EqPoolRunsLaw

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRunsLaw.lean
   Revision 09a15d4ccecb905ab16935211bb858940ddeeda6.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-pool-runs-law.md. -/

@[expose] public section

namespace SSA.Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

variable {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

/-- Two regions whose trees are equal on runs as pools, wherever both are valid on runs, are equal
on runs at each part of a precondition at which both are valid on runs. -/
theorem _root_.SSA.Ref.poolEqAtRuns_of {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (hv : (scRuns T).ValidReg L s P) (hv' : (scRuns T).ValidReg L s' P)
    (h : ∀ γ, PoolEqTRuns T (s.den γ) (s'.den γ)) : PoolEqAtRuns s s' P :=
  PoolLawProofs.poolEqAtRuns_of hv hv' h

section Pool

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

/-- **An equation of the equality of pools on runs**: both sides are valid on runs, and their trees
are equal on runs at each part of the precondition. -/
theorem _root_.SSA.Ref.ceqRegRuns_pool_iff {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} :
    CEqRegRuns (EqSemRuns.pool T hE hI hW1 hL) L r r' P ↔
      (scRuns T).ValidReg L r P ∧ (scRuns T).ValidReg L r' P ∧ PoolEqAtRuns r r' P :=
  PoolLawProofs.ceqRegRuns_pool_iff hE hI hW1 hL

/-- **What the laws ask of pools, on runs and on the order.**  The equality of pools on runs
satisfies the laws if and only if, for each instance of a law whose two sides are valid on runs, the
trees of the two sides are equal on runs at each part of the precondition. -/
theorem _root_.SSA.Ref.satOrder_pool_iff {𝓔 : CEffAlg T} {Ax : CAx T} {b : Bool} :
    (EqSemRuns.pool T hE hI hW1 hL).SatOrder 𝓔 Ax b ↔
      ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
          {P : CAssn T Γ},
        SSA.RunOrder.Ref.CLaw 𝓔 Ax (fun j => j.ValidOrder) b L r r' P → (scRuns T).ValidReg L r P →
        (scRuns T).ValidReg L r' P → PoolEqAtRuns r r' P :=
  PoolLawProofs.satOrder_pool_iff hE hI hW1 hL

end Pool

/-! ## The eleven laws of threads and locks that are proved with their premises on runs -/

section Thread

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
include hE hW1

/-- The field `newlockDestroy` of `PoolThreadLawsRuns`. -/
theorem _root_.SSA.Ref.poolLawRuns_newlockDestroy {X : Type} [Nominal 𝔸 X] (R : T.Fml) (r : T.Tr X) :
    PoolEqTRuns T (newlockT T R fun ℓ => destroyT T ℓ r) r :=
  PoolLawProofs.poolLawRuns_newlockDestroy hE hW1 R r

/-- The field `acquireRelease` of `PoolThreadLawsRuns`. -/
theorem _root_.SSA.Ref.poolLawRuns_acquireRelease {L : LTyR T.parts Γ l} {F : CAssn T Γ} {m : WithTop ℕ}
    {O : Finset ℕ} (R : FmlIn T Γ) (v : Tm S .pure ξ.ctx (.base T.lck)) (r : CTm T Γ ξ l .reg)
    (hv : (scRuns T).ValidReg L (.acquire v (.release v r))
      (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F))
    (hv' : (scRuns T).ValidReg L r
      (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F)) :
    PoolEqAtRuns (.acquire v (.release v r)) r
      (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F) :=
  PoolLawProofs.poolLawRuns_acquireRelease hE hW1 R v r hv hv'

/-- The field `joinJoin` of `PoolThreadLawsRuns`. -/
theorem _root_.SSA.Ref.poolLawRuns_joinJoin {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X) :
    PoolEqTRuns T (joinT T a (joinT T b r)) (joinT T b (joinT T a r)) :=
  PoolLawProofs.poolLawRuns_joinJoin hE hW1 a b r

/-- The field `detachJoin` of `PoolThreadLawsRuns`. -/
theorem _root_.SSA.Ref.poolLawRuns_detachJoin {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X) :
    PoolEqTRuns T (detachT T a (joinT T b r)) (joinT T b (detachT T a r)) :=
  PoolLawProofs.poolLawRuns_detachJoin hE hW1 a b r

/-- The field `detachDetach` of `PoolThreadLawsRuns`. -/
theorem _root_.SSA.Ref.poolLawRuns_detachDetach {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X) :
    PoolEqTRuns T (detachT T a (detachT T b r)) (detachT T b (detachT T a r)) :=
  PoolLawProofs.poolLawRuns_detachDetach hE hW1 a b r

/-- The field `detachNewlock` of `PoolThreadLawsRuns`. -/
theorem _root_.SSA.Ref.poolLawRuns_detachNewlock {X : Type} [Nominal 𝔸 X] (a : 𝔸) (R : T.Fml) (r : 𝔸 → T.Tr X) :
    PoolEqTRuns T (detachT T a (newlockT T R r)) (newlockT T R fun ℓ => detachT T a (r ℓ)) :=
  PoolLawProofs.poolLawRuns_detachNewlock hE hW1 a R r

/-- The field `detachAcquire` of `PoolThreadLawsRuns`. -/
theorem _root_.SSA.Ref.poolLawRuns_detachAcquire {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X) :
    PoolEqTRuns T (detachT T a (acquireT T ℓ r)) (acquireT T ℓ (detachT T a r)) :=
  PoolLawProofs.poolLawRuns_detachAcquire hE hW1 a ℓ r

/-- The field `detachRelease` of `PoolThreadLawsRuns`. -/
theorem _root_.SSA.Ref.poolLawRuns_detachRelease {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X) :
    PoolEqTRuns T (detachT T a (releaseT T ℓ r)) (releaseT T ℓ (detachT T a r)) :=
  PoolLawProofs.poolLawRuns_detachRelease hE hW1 a ℓ r

/-- The field `detachDestroy` of `PoolThreadLawsRuns`. -/
theorem _root_.SSA.Ref.poolLawRuns_detachDestroy {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X) :
    PoolEqTRuns T (detachT T a (destroyT T ℓ r)) (destroyT T ℓ (detachT T a r)) :=
  PoolLawProofs.poolLawRuns_detachDestroy hE hW1 a ℓ r

/-- The field `detachFork` of `PoolThreadLawsRuns`. -/
theorem _root_.SSA.Ref.poolLawRuns_detachFork {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z] (a : 𝔸) (P Q : T.Fml)
    (c : T.Tr Z) (r : 𝔸 → T.Tr X) :
    PoolEqTRuns T (detachT T a (forkT T P Q c r)) (forkT T P Q c fun b => detachT T a (r b)) :=
  PoolLawProofs.poolLawRuns_detachFork hE hW1 a P Q c r

/-- The field `forkFork` of `PoolThreadLawsRuns`. -/
theorem _root_.SSA.Ref.poolLawRuns_forkFork {X Z₁ Z₂ : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z₁] [Nominal 𝔸 Z₂]
    (P₁ Q₁ P₂ Q₂ : T.Fml) (c₁ : T.Tr Z₁) (c₂ : T.Tr Z₂) (r : 𝔸 → 𝔸 → T.Tr X) :
    PoolEqTRuns T (forkT T P₁ Q₁ c₁ fun a => forkT T P₂ Q₂ c₂ fun b => r a b)
      (forkT T P₂ Q₂ c₂ fun b => forkT T P₁ Q₁ c₁ fun a => r a b) :=
  PoolLawProofs.poolLawRuns_forkFork hE hW1 P₁ Q₁ P₂ Q₂ c₁ c₂ r

/-- **The goals for the laws of threads and locks, with their premises on runs**: eleven are
theorems, for every model of threads over a machine that is equivariant, with (W1); the three laws
of `fork` that are left are the hypothesis. -/
theorem _root_.SSA.Ref.poolThreadLawsRuns {𝓔 : CEffAlg T} (hF : PoolForkLawsRuns T 𝓔) :
    PoolThreadLawsRuns T 𝓔 :=
  PoolLawProofs.poolThreadLawsRuns hE hW1 hF

end Thread

/-! ## The bridge at a region, on runs, and `observe` -/
/-- Agreement without a safety premise implies the conditional agreement. -/
theorem _root_.SSA.SC.AgreeAtAll.agreeAt {s s' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (h : AgreeAtAll s s' P) : AgreeAt s s' P := fun γ q hq D hD hqD => by
  obtain ⟨X, i, a, a', k, e, e', ha, ha', hk, hag⟩ := h γ q hq D hD hqD
  exact ⟨X, i, a, a', k, e, e', ha, ha', hk, fun _ _ => hag⟩

/-- **The bridge at a region, with its premises on runs.**  Two regions that are valid on runs and
are two trees of the model that agree along frames, before one continuation, are equal on runs at
each part of the precondition, where no action of the model blocks.  The first segments of the two
trees agree along frames, by the congruence of the agreement for `;` (`AgreeNom.bind`), and that
gives the order on runs of two trees valid on runs (`Pool.EquivR.of_cut`).  Nothing is asked of the
two trees of the model alone: validity on runs of a prefix of a tree is not used. -/
theorem _root_.SSA.SC.AgreeAtAll.poolEqAtRuns (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg} {P : CAssn T Γ} (h : AgreeAtAll s s' P)
    (hv : (scRuns T).ValidReg L s P) (hv' : (scRuns T).ValidReg L s' P) :
    PoolEqAtRuns s s' P :=
  PoolLawProofs.AgreeAtAll.poolEqAtRuns hE hI hW1 hnb h hv hv'

/-- `observe`, as two trees of the model that agree along frames, with no premise of safety: the
text of `agreeAt_observe`. -/
theorem _root_.SSA.Ref.agreeAtAll_observe (hW1 : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} {P : Assn I.toInterpretation (A :: Γ)} {R : CAssn T Γ}
    (e : Tm S .pure Γ A) (r : CTm T (A :: Γ) ξ.g l .reg)
    (hf : ∀ γ, (R.sat γ).Nonempty → (P.fam γ).Functional)
    (hR : R.Entails ((liftA T (P.subst e)).star .top)) :
    AgreeAtAll (.observe A P r) (r.gsubst₁ e) R :=
  PoolLawProofs.agreeAtAll_observe hW1 e r hf hR

/-- **`observe`, with its premises on runs.** -/
theorem _root_.SSA.Ref.poolEqAtRuns_observe (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    {L : LTyR T.parts Γ l} {A : S.Ty} {P : Assn I.toInterpretation (A :: Γ)} {R : CAssn T Γ}
    (e : Tm S .pure Γ A) (r : CTm T (A :: Γ) ξ.g l .reg)
    (hf : ∀ γ, (R.sat γ).Nonempty → (P.fam γ).Functional)
    (hR : R.Entails ((liftA T (P.subst e)).star .top))
    (hv : (scRuns T).ValidReg L (.observe A P r) R)
    (hv' : (scRuns T).ValidReg L (r.gsubst₁ e) R) :
    PoolEqAtRuns (.observe A P r) (r.gsubst₁ e) R :=
  (agreeAtAll_observe hW1 e r hf hR).poolEqAtRuns hE hI hW1 hnb hv hv'

/-- **The goals for the laws that are not laws of threads and are not by `ro`**: `observe` is a
theorem, where no action of the model blocks; the axioms of the model and `observe-discard` are the
hypotheses.  An axiom whose two sides are two trees of the model that agree along frames, before
one continuation (`AgreeAtAll`), is had by `AgreeAtAll.poolEqAtRuns`. -/
theorem _root_.SSA.Ref.poolInnerLawsRuns (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hnb : ∀ a w, I.mach.step a w ≠ some ∅) {Ax : CAx T}
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
      {P : CAssn T Γ}, Ax L s s' P → (scRuns T).ValidReg L s P → (scRuns T).ValidReg L s' P →
      PoolEqAtRuns s s' P)
    (hOD : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
      (P : Assn I.toInterpretation (A :: Γ)) {R : CAssn T Γ} (r : CTm T Γ ξ l .reg),
      (scRuns T).ValidReg L (.observe A P r.wkG) R → (scRuns T).ValidReg L r R →
      PoolEqAtRuns (.observe A P r.wkG) r R) :
    PoolInnerLawsRuns T Ax where
  ax := hAx
  observe e r hf hR hv hv' := poolEqAtRuns_observe hE hI hW1 hnb e r hf hR hv hv'
  observeDiscard := hOD

/-- **The laws by `ro` on the order, at a region, from those on trees.**  The typing premise of the
region that is doubled or moved is valid on runs with its effect clause on the order, at an effect
with `ro`: its tree has `RoR` at each part of the precondition.  For `discard` the premise is in
the total mode: at a part with a start the tree ends on the order (`RoEndsTot`), and at a part with
no start the two sides are equal on runs with nothing asked. -/
theorem _root_.SSA.Ref.poolRoLawsOrder {𝓔 : CEffAlg T} (hEnd : RoEndsTot T 𝓔) (h : PoolRoLawsTrees T) :
    PoolRoLawsOrder T 𝓔 :=
  PoolLawProofs.poolRoLawsOrder hEnd h

/-! ## The assembly -/

/-- **The laws on runs and on the order, from the goals.**  For each instance of a law whose two
sides are valid on runs, the trees of the two sides are equal on runs at each part of the
precondition, if the four groups of goals hold. -/
theorem _root_.SSA.Ref.poolEqAtRuns_ofLaws {𝓔 : CEffAlg T} {Ax : CAx T}
    (hThr : PoolThreadLawsRuns T 𝓔) (hRo : PoolRoLawsOrder T 𝓔) (hIn : PoolInnerLawsRuns T Ax)
    {b : Bool} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg} {P₁ : CAssn T Γ}
    (hl : SSA.RunOrder.Ref.CLaw 𝓔 Ax (fun j => j.ValidOrder) b L s s' P₁)
    (hv : (scRuns T).ValidReg L s P₁) (hv' : (scRuns T).ValidReg L s' P₁) :
    PoolEqAtRuns s s' P₁ :=
  PoolLawProofs.poolEqAtRuns_ofLaws hThr hRo hIn hl hv hv'

/-- **The equality of pools on runs has every law, on the order** (`EqSemRuns.SatOrder`), from the
goals: the three laws of `fork` that are left, the laws by `ro` on the order, and the axioms of the
model with `observe` and `observe-discard`. -/
theorem _root_.SSA.Ref.satOrder_ofPool (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {𝓔 : CEffAlg T} {Ax : CAx T}
    (hF : PoolForkLawsRuns T 𝓔) (hRo : PoolRoLawsOrder T 𝓔) (hIn : PoolInnerLawsRuns T Ax)
    (b : Bool) : (EqSemRuns.pool T hE hI hW1 hL).SatOrder 𝓔 Ax b :=
  (satOrder_pool_iff hE hI hW1 hL).2 fun hl hv hv' =>
    poolEqAtRuns_ofLaws (poolThreadLawsRuns hE hW1 hF) hRo hIn hl hv hv'

export _root_.SSA.Ref (
  poolEqAtRuns_of ceqRegRuns_pool_iff satOrder_pool_iff poolLawRuns_newlockDestroy
  poolLawRuns_acquireRelease poolLawRuns_joinJoin poolLawRuns_detachJoin
  poolLawRuns_detachDetach poolLawRuns_detachNewlock poolLawRuns_detachAcquire
  poolLawRuns_detachRelease poolLawRuns_detachDestroy poolLawRuns_detachFork
  poolLawRuns_forkFork poolThreadLawsRuns agreeAtAll_observe poolEqAtRuns_observe
  poolInnerLawsRuns poolRoLawsOrder poolEqAtRuns_ofLaws satOrder_ofPool)

end SSA.Designated.Ref

namespace SSA.SC.AgreeAtAll
end SSA.SC.AgreeAtAll

namespace SSA.Designated.SC.AgreeAtAll
export _root_.SSA.SC.AgreeAtAll (agreeAt poolEqAtRuns)
end SSA.Designated.SC.AgreeAtAll
