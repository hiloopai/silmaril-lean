module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqTEqCtx.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.CtxSound.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqSound.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.EqTEqCtx

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEqCtx.lean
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
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Sg : Specs I.toInterpretation}
  {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}

section Exits

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

/-- **(P7) for the finite runs, for regions.**  The pools of two regions equal at a type have the
same ends and the same finite traces, at each part of the precondition. -/
theorem _root_.SSA.Designated.SC.TEqAt.showsFin {r r' : CTm T Γ ξ l .reg} (h : TEqAt L r r' P) {γ : I.env Γ}
    {q : LPart 𝔸 W T.Fml} (hq : q ∈ P.sat γ) {D : Finset 𝔸} (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) :
    Pool.ShowsFinS I.Mt T.sem (fun _ => ∅) D (r.den γ) (r'.den γ) q.1 ∧
      Pool.ShowsFinS I.Mt T.sem (fun _ => ∅) D (r'.den γ) (r.den γ) q.1 :=
  _root_.SSA.Designated.SC.TEqAt.proof_showsFin hE hI hW1 hL h hq hD hqD

variable [Nonempty T.Fml]

/-- **Two regions equal at a type have the same exits.**  From each state `h · g` where `(h, ∅)`
with a token is a part of the precondition at an environment `γ`, the scheduler has the same
outcomes of the runs that exit on the two, and no run of either faults.  For a closed program `γ`
is the environment of the empty context. -/
theorem _root_.SSA.Designated.SC.TEqAt.exits_eq {r r' : CTm T Γ ξ l .reg} (h : TEqAt L r r' P) (γ : I.env Γ)
    {h₀ g w : W} {o : Obs} (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ)
    (hj : Join h₀ g w) :
    (∀ x, I.Mt.withSched.ExitsTo (run (St.init (Tree.forget (r.den γ)))) w x ↔
        I.Mt.withSched.ExitsTo (run (St.init (Tree.forget (r'.den γ)))) w x) ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r'.den γ)))) w :=
  _root_.SSA.Designated.SC.TEqAt.proof_exits_eq hE hI hW1 hL h γ hp hj

/-- **Two regions equal at a type have the same `out`**, divergence included, and it is not a
fault: from each state `h · g` where `(h, ∅)` with a token is a part of the precondition at an
environment `γ`.  It is (P7) and then adequacy for pools. -/
theorem _root_.SSA.Designated.SC.TEqAt.out_eq {r r' : CTm T Γ ξ l .reg} (h : TEqAt L r r' P) (γ : I.env Γ)
    {h₀ g w : W} {o : Obs} (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ)
    (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget (r'.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w :=
  PoolEqAt.out_eq hE hI hW1 h.valid_left h.valid_right (h.poolEqAt hE hI hW1 hL) γ hp hj

end Exits

section Ctx

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hSg

/-- **A typed context keeps equality at a type**, if its subterms without the hole are valid. -/
theorem CCtxDer.teqAt_of {R : Bool → CRuleD16 → Prop} (hV : ∀ j, CDerOn Sg 𝓔 Ax R j → j.Safe)
    {r r' : CTm T Γ' ξ' l' .reg} (he : TEqAt L' r r' P') {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) : TEqAt L (C.plug r) (C.plug r') P :=
  (ceqReg_ofTEq_iff_teqAt hE hI hW1).1
    (CCtxDer.sound_of hE hI hW1 hL hSg hV _ ((ceqReg_ofTEq_iff_teqAt hE hI hW1).2 he) hC)

/-- A context whose subterms without the hole are typed without the rules `eq-effect` keeps
equality at a type. -/
theorem CCtxDer.teqAt_plug_noEqEffect (h𝓔 : 𝓔.ActValid)
    {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab) {r r' : CTm T Γ' ξ' l' .reg} (he : TEqAt L' r r' P')
    {C : CCtx T Γ' ξ' l' Γ ξ l .reg} (hC : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) :
    TEqAt L (C.plug r) (C.plug r') P :=
  CCtxDer.teqAt_of hE hI hW1 hL hSg
    (fun _ hj => (CDerOn.valid_std hE hI hW1 hL hSg h𝓔 hR hR' hj).1) he hC

variable
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hAx

/-- **A context typed with any rules keeps equality at a type**, if the two sides of each axiom
are equal at the type when they are valid.  The subterms without the hole may be typed with the
rules `eq-effect`, `det` and `fix-unif`: equality at a type satisfies the laws that are not laws of
threads (`sat_ofTEq_inner`), keeps the predicates of effects (`keepsEff_ofTEq`), has what `det`
asks (`EqSem.ofTEq_detSound`) and has uniformity (`EqSem.ofTEq_unif`). -/
theorem CCtxDer.teqAt_plug (h𝓔 : 𝓔.ActValid) {R : Bool → CRuleD16 → Prop} {r r' : CTm T Γ' ξ' l' .reg}
    (he : TEqAt L' r r' P') {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) : TEqAt L (C.plug r) (C.plug r') P :=
  CCtxDer.teqAt_of hE hI hW1 hL hSg
    (fun _ hj => CDerOn.safe_any hE hI hW1 hL hSg h𝓔 hAx hj) he hC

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
    (hV : ∀ j, CDerOn Sg 𝓔 Ax R j → j.Safe) {r r' : CTm T Γ' ξ' l' .reg}
    (he : TEqAt L' r r' P') {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (∀ x, I.Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r).den γ)))) w x ↔
        I.Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r').den γ)))) w x) ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  (CCtxDer.teqAt_of hE hI hW1 hL hSg hV he hC).exits_eq hE hI hW1 hL γ hp hj

/-- **Two regions equal at a type have the same `out` in every typed context** whose subterms
without the hole are valid, divergence included; and it is not a fault. -/
theorem CCtxDer.out_eq_of_teqAt_of {R : Bool → CRuleD16 → Prop}
    (hV : ∀ j, CDerOn Sg 𝓔 Ax R j → j.Safe) {r r' : CTm T Γ' ξ' l' .reg}
    (he : TEqAt L' r r' P') {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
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
    {R : Bool → CRuleD16 → Prop} {r r' : CTm T Γ' ξ' l' .reg}
    (he : TEqAt L' r r' P') {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (∀ x, I.Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r).den γ)))) w x ↔
        I.Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r').den γ)))) w x) ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  (CCtxDer.teqAt_plug hE hI hW1 hL hSg hAx h𝓔 he hC).exits_eq hE hI hW1 hL γ hp hj

/-- **(G6): two regions equal at a type have the same `out` in every context typed with any
rules**, divergence included, and it is not a fault; if the two sides of each axiom are equal at
the type when they are valid.  There is no derivation of an equation here. -/
theorem CCtxDer.out_eq_of_teqAt (h𝓔 : 𝓔.ActValid)
    {R : Bool → CRuleD16 → Prop} {r r' : CTm T Γ' ξ' l' .reg}
    (he : TEqAt L' r r' P') {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  (CCtxDer.teqAt_plug hE hI hW1 hL hSg hAx h𝓔 he hC).out_eq hE hI hW1 hL γ hp hj

/-- **Contextual equivalence from an equation derived with no law of threads.**  The equation
and the context may be derived with any rules, `eq-effect`, `det` and `fix-unif` too.  Then `C[r]`
and `C[r']` have the same `out`, divergence included, from each state of the precondition of the
context; and it is not a fault.  Nothing is asked of pools. -/
theorem CCtxDer.out_eq_of_eq_inner (h𝓔 : 𝓔.ActValid)
    {R R' : Bool → CRuleD16 → Prop} {r r' : CTm T Γ' ξ' l' .reg}
    (he : CDerOn Sg 𝓔 Ax R (.eqReg false L' r r' P')) {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg 𝓔 Ax R' L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  CCtxDer.out_eq_of_teqAt hE hI hW1 hL hSg hAx h𝓔
    (CDerOn.teqAt_inner hE hI hW1 hL hSg h𝓔 hAx he) hC γ hp hj

/-- **Contextual equivalence from an equation derived with the laws of threads.**  The equation
is derived with the rules `R`, and the equality of pools is to satisfy the laws, where `R true`
has the rule `law`, and to have what `det` and `fix-unif` ask, where `R true` has them.  The equation may use
the rules `eq-effect`, and the context is typed with any rules.  Then `C[r]` and `C[r']` have the
same `out` from each state of the precondition of the context; and it is not a fault. -/
theorem CCtxDer.out_eq_of_eq_thr (h𝓔 : 𝓔.ActValid) {R R' : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSem.pool T hE hI hW1 hL).Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSem.pool T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSem.pool T hE hI hW1 hL).Unif) {r r' : CTm T Γ' ξ' l' .reg}
    (he : CDerOn Sg 𝓔 Ax R (.eqReg true L' r r' P')) {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg 𝓔 Ax R' L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  CCtxDer.proof_out_eq_of_eq_thr hE hI hW1 hL hSg hAx h𝓔 hLaw hDet hU he hC γ hp hj

end CtxExits

end Ref

end SSA.Designated
