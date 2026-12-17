module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqCtx.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.CtxSound.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqTEqSound.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Conc.EqTEqCtx

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEqCtx.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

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

section Ctx

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hSg

/-- **A typed context keeps equality at a type**, if its subterms without the hole are valid. -/
theorem CCtxDer.teqAt_of {R : Bool → CRuleD16 → Prop} (hV : ∀ j, CDerOn Sg.lift 𝓔 Ax R j → j.SafeByThread)
    {r r' : CTm T Γ' ξ' l' .reg} (he : TEqAt L' r r' P') {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg.lift 𝓔 Ax R L' P' (.reg L C P)) : TEqAt L (C.plug r) (C.plug r') P :=
  (ceqReg_ofTEq_iff_teqAt hE hI hW1).1
    (CCtxDer.sound_of hE hI hW1 hL hSg hV _ ((ceqReg_ofTEq_iff_teqAt hE hI hW1).2 he) hC)

/-- A context whose subterms without the hole are typed without the rules `eq-effect` keeps
equality at a type. -/
theorem CCtxDer.teqAt_plug_noEqEffect (h𝓔 : 𝓔.ActValid)
    {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab) {r r' : CTm T Γ' ξ' l' .reg} (he : TEqAt L' r r' P')
    {C : CCtx T Γ' ξ' l' Γ ξ l .reg} (hC : CCtxDer Sg.lift 𝓔 Ax R L' P' (.reg L C P)) :
    TEqAt L (C.plug r) (C.plug r') P :=
  CCtxDer.teqAt_of hE hI hW1 hL hSg
    (fun _ hj => (CDerOn.valid_std hE hI hW1 hL hSg h𝓔 hA1 hR hR' hj).1) he hC

variable
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hAx

theorem CCtxDer.teqAt_plug (h𝓔 : 𝓔.ActValid) {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1) {r r' : CTm T Γ' ξ' l' .reg}
    (he : TEqAt L' r r' P') {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg.lift 𝓔 Ax R L' P' (.reg L C P)) : TEqAt L (C.plug r) (C.plug r') P :=
  CCtxDer.teqAt_of hE hI hW1 hL hSg
    (fun _ hj => CDerOn.safe_any hE hI hW1 hL hSg h𝓔 hAx hA1 hj) he hC

end Ctx

section CtxExits

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hSg

/-- **Two regions equal at a type have the same exits in every typed context** whose subterms
without the hole are valid: from each state of the precondition of the context, the scheduler has
the same outcomes of the runs that exit on `C[r]` and `C[r']`, and no run of either faults. -/
theorem CCtxDer.exits_eq_of_teqAt_of {R : Bool → CRuleD16 → Prop}
    (hV : ∀ j, CDerOn Sg.lift 𝓔 Ax R j → j.SafeByThread) {r r' : CTm T Γ' ξ' l' .reg}
    (he : TEqAt L' r r' P') {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg.lift 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (∀ x, I.Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r).den γ)))) w x ↔
        I.Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r').den γ)))) w x) ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  (CCtxDer.teqAt_of hE hI hW1 hL hSg hV he hC).exits_eq hE hI hW1 hL γ hp hj

/-- **Two regions equal at a type have the same `out` in every typed context** whose subterms
without the hole are valid, divergence included; and it is not a fault. -/
theorem CCtxDer.out_eq_of_teqAt_of {R : Bool → CRuleD16 → Prop}
    (hV : ∀ j, CDerOn Sg.lift 𝓔 Ax R j → j.SafeByThread) {r r' : CTm T Γ' ξ' l' .reg}
    (he : TEqAt L' r r' P') {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg.lift 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  (CCtxDer.teqAt_of hE hI hW1 hL hSg hV he hC).out_eq hE hI hW1 hL γ hp hj

variable
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hAx

/-- **Two regions equal at a type have the same exits in every context typed with any rules**,
the rules `eq-effect` too, if the two sides of each axiom are equal at the type when they are
valid.  There is no derivation of an equation here. -/
theorem CCtxDer.exits_eq_of_teqAt (h𝓔 : 𝓔.ActValid)
    {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    {r r' : CTm T Γ' ξ' l' .reg}
    (he : TEqAt L' r r' P') {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg.lift 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (∀ x, I.Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r).den γ)))) w x ↔
        I.Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r').den γ)))) w x) ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  (CCtxDer.teqAt_plug hE hI hW1 hL hSg hAx h𝓔 hA1 he hC).exits_eq hE hI hW1 hL γ hp hj

/-- **(G6): two regions equal at a type have the same `out` in every context typed with any
rules**, divergence included, and it is not a fault; if the two sides of each axiom are equal at
the type when they are valid.  There is no derivation of an equation here. -/
theorem CCtxDer.out_eq_of_teqAt (h𝓔 : 𝓔.ActValid)
    {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    {r r' : CTm T Γ' ξ' l' .reg}
    (he : TEqAt L' r r' P') {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg.lift 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  (CCtxDer.teqAt_plug hE hI hW1 hL hSg hAx h𝓔 hA1 he hC).out_eq hE hI hW1 hL γ hp hj

theorem CCtxDer.out_eq_of_eq_inner (h𝓔 : 𝓔.ActValid)
    {R R' : Bool → CRuleD16 → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hA1' : ∀ b, R' b .acquire1 → 𝓔.NoAcquire1) {r r' : CTm T Γ' ξ' l' .reg}
    (he : CDerOn Sg.lift 𝓔 Ax R (.eqReg false L' r r' P')) {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg.lift 𝓔 Ax R' L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  CCtxDer.out_eq_of_teqAt hE hI hW1 hL hSg hAx h𝓔 hA1'
    (CDerOn.teqAt_inner hE hI hW1 hL hSg h𝓔 hAx hA1 he) hC γ hp hj

theorem CCtxDer.out_eq_of_eq_thrS (h𝓔 : 𝓔.ActValid) {R R' : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1) (hA1' : ∀ b, R' b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : R true .law → SC.EqSem.Sat (Designated.SC.EqSem.pool T hE hI hW1 hL) (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (Designated.SC.EqSem.pool T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (Designated.SC.EqSem.pool T hE hI hW1 hL).Unif) {r r' : CTm T Γ' ξ' l' .reg}
    (he : CDerOn Sg.lift 𝓔 Ax R (.eqReg true L' r r' P')) {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg.lift 𝓔 Ax R' L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  CCtxDer.proof_out_eq_of_eq_thrS hE hI hW1 hL hSg hAx h𝓔 hA1 hA1' hLaw hDet hU he hC γ hp hj

end CtxExits

end Ref

end SSA.Vff77e904
