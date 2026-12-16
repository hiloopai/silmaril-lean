module

public import Silmaril.SSA.Krishnaswami.Conc.EqTEqCtx.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqTEqLaw.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqTEqEff.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqTEqDetLe.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqTEqUnif.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPoolBridgeFin.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.CtxSound.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.ShowsFinClosed.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.EqTEqCtx

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqCtx.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {𝓔 : CEffAlgRev T} {Ax : CAx T}
  {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
  {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}

/-- Two regions equal at a type are equal at the postcondition that has every result. -/
theorem TEqAtRev.teq_univ {r r' : CTm T Γ l .reg} (h : TEqAtRev L r r' P) {γ : I.env Γ}
    {q : LPart 𝔸 W T.Fml} (hq : q ∈ P.sat γ) {D : Finset 𝔸} (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) :
    I.Mt.TEqRev T.sem (fun _ => Set.univ) (fun _ => ∅) D (r.den γ) (r'.den γ) q.1 :=
  TEqAtRev.proof_teq_univ h hq hD hqD

section Exits

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

/-- **(P7) for the finite runs, for regions.**  The pools of two regions equal at a type have the
same ends and the same finite traces, at each part of the precondition. -/
theorem TEqAtRev.showsFin {r r' : CTm T Γ l .reg} (h : TEqAtRev L r r' P) {γ : I.env Γ}
    {q : LPart 𝔸 W T.Fml} (hq : q ∈ P.sat γ) {D : Finset 𝔸} (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) :
    Pool.ShowsFinS I.Mt T.sem (fun _ => ∅) D (r.den γ) (r'.den γ) q.1 ∧
      Pool.ShowsFinS I.Mt T.sem (fun _ => ∅) D (r'.den γ) (r.den γ) q.1 :=
  TEqAtRev.proof_showsFin hE hI hW1 hL h hq hD hqD

variable [Nonempty T.Fml]

/-- **Two regions equal at a type have the same exits.**  From each state `h · g` where `(h, ∅)`
with a token is a part of the precondition at an environment `γ`, the scheduler has the same
outcomes of the runs that exit on the two, and no run of either faults.  For a closed program `γ`
is the environment of the empty context. -/
theorem TEqAtRev.exits_eq {r r' : CTm T Γ l .reg} (h : TEqAtRev L r r' P) (γ : I.env Γ)
    {h₀ g w : W} {o : Obs} (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ)
    (hj : Join h₀ g w) :
    (∀ x, I.Mt.withSched.ExitsTo (run (St.init (Tree.forget (r.den γ)))) w x ↔
        I.Mt.withSched.ExitsTo (run (St.init (Tree.forget (r'.den γ)))) w x) ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r'.den γ)))) w :=
  TEqAtRev.proof_exits_eq hE hI hW1 hL h γ hp hj

/-- **Two regions equal at a type, of a bounded depth of thread nodes, have the same `out`**, and
it is not a fault: the hypothesis is that the two denotations at `γ` are cut at a depth `k`. -/
theorem TEqAtRev.out_eq_of_depth {r r' : CTm T Γ l .reg} (h : TEqAtRev L r r' P) (γ : I.env Γ)
    {k : ℕ} (hk : Tree.trunc k (r.den γ) = r.den γ) (hk' : Tree.trunc k (r'.den γ) = r'.den γ)
    {h₀ g w : W} {o : Obs} (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ)
    (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget (r'.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w :=
  TEqAtRev.proof_out_eq_of_depth hE hI hW1 hL h γ hk hk' hp hj

end Exits

section Ctx

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hSg

/-- **A typed context keeps equality at a type**, if its subterms without the hole are valid. -/
theorem CCtxDerRev.teqAt_of {R : CRuleRev → Prop} (hV : ∀ j, CDerOnRev Sg 𝓔 Ax R j → j.Safe)
    {r r' : CTm T Γ' l' .reg} (he : TEqAtRev L' r r' P') {C : CCtx T Γ' l' Γ l .reg}
    (hC : CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L C P)) : TEqAtRev L (C.plug r) (C.plug r') P :=
  CCtxDerRev.proof_teqAt_of hE hI hW1 hL hSg hV he hC

variable (hW2 : NomSepAlg.W2 𝔸 W)

include hW2

/-- A context whose subterms without the hole are typed without the rules `eq-effect` keeps
equality at a type. -/
theorem CCtxDerRev.teqAt_plug_noEqEffect {R : CRuleRev → Prop} (hR : ¬ R .eqEffectReg)
    (hR' : ¬ R .eqEffectLab) {r r' : CTm T Γ' l' .reg} (he : TEqAtRev L' r r' P')
    {C : CCtx T Γ' l' Γ l .reg} (hC : CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L C P)) :
    TEqAtRev L (C.plug r) (C.plug r') P :=
  CCtxDerRev.teqAt_of hE hI hW1 hL hSg
    (fun _ hj => (CDerOnRev.valid_std hE hI hW1 hW2 hL hSg hR hR' hj).1) he hC

variable
  (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidRegRev L s P → CValidRegRev L s' P → TEqAtRev L s s' P)

include hAx

/-- **A context typed with any rules keeps equality at a type**, if the two sides of each axiom
are equal at the type when they are valid.  The subterms without the hole may be typed with the
rules `eq-effect`, `det` and `fix-unif`: equality at a type satisfies the laws that are not laws of
threads (`sat_ofTEq_inner`), keeps the predicates of effects (`keepsEff_ofTEq`), has what `det`
asks (`EqSem.ofTEq_detSound`) and has uniformity (`EqSem.ofTEq_unif`). -/
theorem CCtxDerRev.teqAt_plug {R : CRuleRev → Prop} {r r' : CTm T Γ' l' .reg}
    (he : TEqAtRev L' r r' P') {C : CCtx T Γ' l' Γ l .reg}
    (hC : CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L C P)) : TEqAtRev L (C.plug r) (C.plug r') P :=
  CCtxDerRev.proof_teqAt_plug hE hI hW1 hL hSg hW2 hAx he hC

end Ctx

section CtxExits

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hSg

/-- **Two regions equal at a type have the same exits in every typed context** whose subterms
without the hole are valid: from each state of the precondition of the context, the scheduler has
the same outcomes of the runs that exit on `C[r]` and `C[r']`, and no run of either faults. -/
theorem CCtxDerRev.exits_eq_of_teqAt_of {R : CRuleRev → Prop}
    (hV : ∀ j, CDerOnRev Sg 𝓔 Ax R j → j.Safe) {r r' : CTm T Γ' l' .reg}
    (he : TEqAtRev L' r r' P') {C : CCtx T Γ' l' Γ l .reg}
    (hC : CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (∀ x, I.Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r).den γ)))) w x ↔
        I.Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r').den γ)))) w x) ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  (CCtxDerRev.teqAt_of hE hI hW1 hL hSg hV he hC).exits_eq hE hI hW1 hL γ hp hj

variable (hW2 : NomSepAlg.W2 𝔸 W)
  (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidRegRev L s P → CValidRegRev L s' P → TEqAtRev L s s' P)

include hW2 hAx

/-- **Two regions equal at a type have the same exits in every context typed with any rules**,
the rules `eq-effect` too, if the two sides of each axiom are equal at the type when they are
valid.  There is no derivation of an equation here. -/
theorem CCtxDerRev.exits_eq_of_teqAt {R : CRuleRev → Prop} {r r' : CTm T Γ' l' .reg}
    (he : TEqAtRev L' r r' P') {C : CCtx T Γ' l' Γ l .reg}
    (hC : CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (∀ x, I.Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r).den γ)))) w x ↔
        I.Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r').den γ)))) w x) ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  (CCtxDerRev.teqAt_plug hE hI hW1 hL hSg hW2 hAx he hC).exits_eq hE hI hW1 hL γ hp hj

/-- **And the same `out`, for programs of a bounded depth of thread nodes**: if the denotations of
`C[r]` and `C[r']` at `γ` are cut at a depth `k`, the scheduler has the same `out` on the two, and it
is not a fault. -/
theorem CCtxDerRev.out_eq_of_teqAt_of_depth {R : CRuleRev → Prop} {r r' : CTm T Γ' l' .reg}
    (he : TEqAtRev L' r r' P') {C : CCtx T Γ' l' Γ l .reg}
    (hC : CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {k : ℕ}
    (hk : Tree.trunc k ((C.plug r).den γ) = (C.plug r).den γ)
    (hk' : Tree.trunc k ((C.plug r').den γ) = (C.plug r').den γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  (CCtxDerRev.teqAt_plug hE hI hW1 hL hSg hW2 hAx he hC).out_eq_of_depth hE hI hW1 hL γ hk hk'
    hp hj

end CtxExits

end Ref

end SSA
