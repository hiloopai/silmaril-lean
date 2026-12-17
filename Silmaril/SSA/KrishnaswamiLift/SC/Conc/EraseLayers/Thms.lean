module

public import Silmaril.SSA.KrishnaswamiPoolOrders.Compatibility.Orders.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EraseLayers.Thms
public import Silmaril.SSA.KrishnaswamiLift.SC.Conc.EraseLayers.Defs
import Silmaril.Proofs.SSA.KrishnaswamiLift.SC.Conc.EraseLayers

/-!
**Neel Krishnaswami**, *ssa-v2*, `lean/SSA/SC/Conc/EraseLayers.lean`
at `2cf150eaba886f3be0bd3ebb420418dd3dac3aef`. See `NOTICES/KrishnaswamiSSA`.

Silmaril restricts the earlier equality to revised contexts and
replays the author's symmetry, transitivity and erasure arguments.
-/

public section

namespace SSA.V2cf150ea

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Sg : Specs I.toInterpretation}
  {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}

/-- Swap the two outcomes and their fault-freedom proofs in every test. -/
theorem _root_.SSA.V2cf150ea.SC.CtxEqAt.symm {R : Bool → CRuleD16 → Prop} {r r' : CTm T Γ' ξ' l' .reg}
    (h : SC.CtxEqAt Sg 𝓔 Ax R L' P' r r') : SC.CtxEqAt Sg 𝓔 Ax R L' P' r' r :=
  fun hC γ _ _ _ _ hp hj => by
    obtain ⟨h1, h2, h3⟩ := h hC γ hp hj
    exact ⟨h1.symm, h3, h2⟩

/-- Compose comparisons in the same test and retain fault freedom of both endpoints. -/
theorem _root_.SSA.V2cf150ea.SC.CtxEqAt.trans {R : Bool → CRuleD16 → Prop} {r r' r'' : CTm T Γ' ξ' l' .reg}
    (h : SC.CtxEqAt Sg 𝓔 Ax R L' P' r r') (h' : SC.CtxEqAt Sg 𝓔 Ax R L' P' r' r'') :
    SC.CtxEqAt Sg 𝓔 Ax R L' P' r r'' :=
  fun hC γ _ _ _ _ hp hj =>
    let left := h hC γ hp hj
    let right := h' hC γ hp hj
    ⟨left.1.trans right.1, left.2.1, right.2.2⟩

section Layers

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hSg

/-- **(R1), for one erasure.**  Two valid regions with the same erasure have the same `out` in
every context of the calculus typed without the rules `eq-effect`, from each state of the
precondition of the context; and neither faults. -/
theorem CCtxDer.out_eq_of_er_eq (h𝓔 : 𝓔.ActValid)
    {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab) {r r' : CTm T Γ' ξ' l' .reg} (hv : CValidReg L' r P')
    (hv' : CValidReg L' r' P') (he : r.erased = r'.erased) {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg.lift 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  Vff77e904.Ref.CCtxDer.out_eq_of_er_eq hE hI hW1 hL hSg h𝓔 hA1 hR hR' hv hv' he hC.toPrevious γ hp hj

omit [Nonempty T.Fml] hI hL hSg in
/-- Two regions equal by the contexts of the calculus have erasures with the same `out` in every
typed context, and neither erasure faults. -/
theorem _root_.SSA.V2cf150ea.SC.CtxEqAt.out_er {R : Bool → CRuleD16 → Prop} {r r' : CTm T Γ' ξ' l' .reg}
    (h : SC.CtxEqAt Sg 𝓔 Ax R L' P' r r') {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg.lift 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init ((C.plug r).erased.tree T (I.cenv ξ γ)))) w =
        I.Mt.withSched.out (run (St.init ((C.plug r').erased.tree T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r).erased.tree T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r').erased.tree T (I.cenv ξ γ)))) w :=
  Proofs.out_er hE hW1 h hC γ hp hj

variable
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hAx

/-- **(R1), for one erasure, in a context typed with any rules.**  Two valid regions with the same
erasure have the same `out` in every context of the calculus, the rules `eq-effect` allowed in its
other subterms, if the two sides of each axiom are equal at the type when they are valid. -/
theorem CCtxDer.out_eq_of_er_eq_any (h𝓔 : 𝓔.ActValid)
    {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    {r r' : CTm T Γ' ξ' l' .reg}
    (hv : CValidReg L' r P') (hv' : CValidReg L' r' P') (he : r.erased = r'.erased)
    {C : CCtx T Γ' ξ' l' Γ ξ l .reg} (hC : CCtxDer Sg.lift 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ)
    {h₀ g w : W} {o : Obs} (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ)
    (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  Vff77e904.Ref.CCtxDer.out_eq_of_er_eq_any hE hI hW1 hL hSg hAx h𝓔 hA1 hv hv' he hC.toPrevious γ hp hj

/-- **Two valid regions with the same erasure are equal by the contexts of the calculus.** -/
theorem _root_.SSA.V2cf150ea.SC.CtxEqAt.of_er_eq (h𝓔 : 𝓔.ActValid)
    {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    {r r' : CTm T Γ' ξ' l' .reg}
    (hv : CValidReg L' r P') (hv' : CValidReg L' r' P') (he : r.erased = r'.erased) :
    SC.CtxEqAt Sg 𝓔 Ax R L' P' r r' :=
  SC.CtxEqAt.ofPrevious
    (Vff77e904.SC.CtxEqAt.of_er_eq hE hI hW1 hL hSg hAx h𝓔 hA1 hv hv' he)

/-- **(T3), for the contexts of the calculus**: the two sides of an equation derived with no law
of threads are equal by the contexts of the calculus, typed with any rules. -/
theorem CDerOn.ctxEqAt_inner (h𝓔 : 𝓔.ActValid)
    {R R' : Bool → CRuleD16 → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hA1' : ∀ b, R' b .acquire1 → 𝓔.NoAcquire1) {r r' : CTm T Γ' ξ' l' .reg}
    (he : CDerOn Sg.lift 𝓔 Ax R (.eqReg false L' r r' P')) : SC.CtxEqAt Sg 𝓔 Ax R' L' P' r r' :=
  SC.CtxEqAt.ofPrevious
    (Vff77e904.Ref.CDerOn.ctxEqAt_inner hE hI hW1 hL hSg hAx h𝓔 hA1 hA1' he.toPrevious)

/-- **(T3), for the contexts of the calculus, with the laws of threads**, under the hypotheses of
`CCtxDer.out_eq_of_eq_thrS`. -/
theorem CDerOn.ctxEqAt_thrS (h𝓔 : 𝓔.ActValid) {R R' : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1) (hA1' : ∀ b, R' b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : R true .law → Vff77e904.SC.EqSem.Sat (PoolOrders.SC.EqSem.poolS T hE hI hW1 hL)
      (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (PoolOrders.SC.EqSem.poolS T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (PoolOrders.SC.EqSem.poolS T hE hI hW1 hL).Unif) {r r' : CTm T Γ' ξ' l' .reg}
    (he : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L' r r' P')) : SC.CtxEqAt Sg 𝓔 Ax R' L' P' r r' :=
  SC.CtxEqAt.ofPrevious
    (Vff77e904.Ref.CDerOn.ctxEqAt_thrS hE hI hW1 hL hSg hAx h𝓔 hA1 hA1' hLaw hDet hU he.toPrevious)

/-- **(R2), down, for an equation derived with no law of threads.**  The equation and the context
may be derived with any rules.  Then the erasures of `C[r]` and of `C[r']` have the same `out`,
divergence included, from each state of the precondition of the context; and neither faults. -/
theorem CCtxDer.out_er_eq_of_eq_inner (h𝓔 : 𝓔.ActValid)
    {R R' : Bool → CRuleD16 → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hA1' : ∀ b, R' b .acquire1 → 𝓔.NoAcquire1) {r r' : CTm T Γ' ξ' l' .reg}
    (he : CDerOn Sg.lift 𝓔 Ax R (.eqReg false L' r r' P')) {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg.lift 𝓔 Ax R' L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init ((C.plug r).erased.tree T (I.cenv ξ γ)))) w =
        I.Mt.withSched.out (run (St.init ((C.plug r').erased.tree T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r).erased.tree T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r').erased.tree T (I.cenv ξ γ)))) w :=
  Vff77e904.Ref.CCtxDer.out_er_eq_of_eq_inner hE hI hW1 hL hSg hAx h𝓔 hA1 hA1' he.toPrevious hC.toPrevious γ
    hp hj

/-- **(R2), down, for an equation derived with the laws of threads**, under the hypotheses of
`CCtxDer.out_eq_of_eq_thrS`. -/
theorem CCtxDer.out_er_eq_of_eq_thrS (h𝓔 : 𝓔.ActValid) {R R' : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1) (hA1' : ∀ b, R' b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : R true .law → Vff77e904.SC.EqSem.Sat (PoolOrders.SC.EqSem.poolS T hE hI hW1 hL)
      (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (PoolOrders.SC.EqSem.poolS T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (PoolOrders.SC.EqSem.poolS T hE hI hW1 hL).Unif) {r r' : CTm T Γ' ξ' l' .reg}
    (he : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L' r r' P')) {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg.lift 𝓔 Ax R' L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init ((C.plug r).erased.tree T (I.cenv ξ γ)))) w =
        I.Mt.withSched.out (run (St.init ((C.plug r').erased.tree T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r).erased.tree T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r').erased.tree T (I.cenv ξ γ)))) w :=
  Vff77e904.Ref.CCtxDer.out_er_eq_of_eq_thrS hE hI hW1 hL hSg hAx h𝓔 hA1 hA1' hLaw hDet hU he.toPrevious
    hC.toPrevious γ hp hj

end Layers

end Ref

end SSA.V2cf150ea
