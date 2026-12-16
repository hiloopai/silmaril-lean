module

public import Silmaril.SSA.Krishnaswami.Conc.EqTEqLaw.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqTEqEff.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqPoolBridgeFin.Thms
public import Silmaril.SSA.Krishnaswami.Conc.CtxSound.Thms
public import Silmaril.SSA.Krishnaswami.Thread.ShowsFinClosed.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Conc.EqTEqCtx

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqCtx.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Equality at a type in a context: the exits of the program
(notes/concurrent/theorems.md (T3), (T4), (G6); model.md 5.12, (P6), (P7))

Two regions that are equal at a type (`TEqAt`, `Conc/EqTEqAt.lean`) are equal at the type in every
typed context of the calculus, and then the scheduler has the same outcomes of the runs that exit
on the two programs, and no run of either faults.  The contexts may be typed with any rules, the
rules `eq-effect` too: equality at a type keeps the predicates of effects (`keepsEff_ofTEq`),
which is not proved of the equality of pools.

What is not said is that the two programs diverge together: equality at a type gives the finite
half of the order of pools for all thread trees (`poolBridgeTFin`), and the other half for trees of
a bounded depth of thread nodes (`poolBridgeT_of_depth`).

* `TEqAt.teq_univ`: equality at a type, at the postcondition that has every result.
* `TEqAt.showsFin`: the pools of two regions equal at a type have the same ends and the same finite
  traces, at each part of the precondition.
* `TEqAt.exits_eq`: **two regions equal at a type have the same exits**: from each state `h · g`
  where `(h, ∅)` with a token is a part of the precondition, the scheduler has the same outcomes
  `νB. (x, w')` of the runs that exit on the two, and no run of either faults.  So neither `out` is a
  fault, and the two have the same outcomes other than `⊥` (`Pool.out_exits_closed_of_showsFin`).
* `TEqAt.out_eq_of_depth`: if the two denotations are cut at a depth of thread nodes, the two have
  the same `out`.
* `CCtxDer.teqAt_of`: **a typed context keeps equality at a type**, if its subterms without the
  hole are valid; `CCtxDer.teqAt_plug_noEqEffect`: when they are typed without `eq-effect`;
  `CCtxDer.teqAt_plug`: when they are typed with any rules, if the two sides of each axiom are equal
  at the type.
* `CCtxDer.exits_eq_of_teqAt_of`, `CCtxDer.exits_eq_of_teqAt`: **two regions equal at a type have
  the same exits in every typed context.**
* `CCtxDer.out_eq_of_teqAt_of_depth`: and the same `out`, if the denotations of the two programs
  are cut at a depth of thread nodes.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
  {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}

/-- Two regions equal at a type are equal at the postcondition that has every result. -/
theorem TEqAt.teq_univ {r r' : CTm T Γ l .reg} (h : TEqAt L r r' P) {γ : I.env Γ}
    {q : LPart 𝔸 W T.Fml} (hq : q ∈ P.sat γ) {D : Finset 𝔸} (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) :
    I.Mt.TEq T.sem (fun _ => Set.univ) (fun _ => ∅) D (r.den γ) (r'.den γ) q.1 :=
  TEqAt.proof_teq_univ h hq hD hqD

section Exits

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

/-- **(P7) for the finite runs, for regions.**  The pools of two regions equal at a type have the
same ends and the same finite traces, at each part of the precondition. -/
theorem TEqAt.showsFin {r r' : CTm T Γ l .reg} (h : TEqAt L r r' P) {γ : I.env Γ}
    {q : LPart 𝔸 W T.Fml} (hq : q ∈ P.sat γ) {D : Finset 𝔸} (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) :
    Pool.ShowsFinS I.Mt T.sem (fun _ => ∅) D (r.den γ) (r'.den γ) q.1 ∧
      Pool.ShowsFinS I.Mt T.sem (fun _ => ∅) D (r'.den γ) (r.den γ) q.1 :=
  TEqAt.proof_showsFin hE hI hW1 hL h hq hD hqD

variable [Nonempty T.Fml]

/-- **Two regions equal at a type have the same exits.**  From each state `h · g` where `(h, ∅)`
with a token is a part of the precondition at an environment `γ`, the scheduler has the same
outcomes of the runs that exit on the two, and no run of either faults.  For a closed program `γ`
is the environment of the empty context. -/
theorem TEqAt.exits_eq {r r' : CTm T Γ l .reg} (h : TEqAt L r r' P) (γ : I.env Γ)
    {h₀ g w : W} {o : Obs} (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ)
    (hj : Join h₀ g w) :
    (∀ x, I.Mt.withSched.ExitsTo (run (St.init (Tree.forget (r.den γ)))) w x ↔
        I.Mt.withSched.ExitsTo (run (St.init (Tree.forget (r'.den γ)))) w x) ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r'.den γ)))) w :=
  TEqAt.proof_exits_eq hE hI hW1 hL h γ hp hj

/-- **Two regions equal at a type, of a bounded depth of thread nodes, have the same `out`**, and
it is not a fault: the hypothesis is that the two denotations at `γ` are cut at a depth `k`. -/
theorem TEqAt.out_eq_of_depth {r r' : CTm T Γ l .reg} (h : TEqAt L r r' P) (γ : I.env Γ)
    {k : ℕ} (hk : Tree.trunc k (r.den γ) = r.den γ) (hk' : Tree.trunc k (r'.den γ) = r'.den γ)
    {h₀ g w : W} {o : Obs} (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ)
    (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget (r'.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w :=
  TEqAt.proof_out_eq_of_depth hE hI hW1 hL h γ hk hk' hp hj

end Exits

section Ctx

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hLP : ∀ p : Part 𝔸 W T.Fml, LocksPrecise T.sem p)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hLP hSg

/-- **A typed context keeps equality at a type**, if its subterms without the hole are valid. -/
theorem CCtxDer.teqAt_of {R : CRule → Prop} (hV : ∀ j, CDerOn Sg 𝓔 Ax R j → j.Safe)
    {r r' : CTm T Γ' l' .reg} (he : TEqAt L' r r' P') {C : CCtx T Γ' l' Γ l .reg}
    (hC : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) : TEqAt L (C.plug r) (C.plug r') P :=
  CCtxDer.proof_teqAt_of hE hI hW1 hL hLP hSg hV he hC

variable (hW2 : NomSepAlg.W2 𝔸 W)

include hW2

/-- A context whose subterms without the hole are typed without the rules `eq-effect` keeps
equality at a type. -/
theorem CCtxDer.teqAt_plug_noEqEffect {R : CRule → Prop} (hR : ¬ R .eqEffectReg)
    (hR' : ¬ R .eqEffectLab) {r r' : CTm T Γ' l' .reg} (he : TEqAt L' r r' P')
    {C : CCtx T Γ' l' Γ l .reg} (hC : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) :
    TEqAt L (C.plug r) (C.plug r') P :=
  CCtxDer.teqAt_of hE hI hW1 hL hLP hSg
    (fun _ hj => (CDerOn.valid_std hE hI hW1 hW2 hL hSg hR hR' hj).1) he hC

variable
  (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hAx

/-- **A context typed with any rules keeps equality at a type**, if the two sides of each axiom
are equal at the type when they are valid.  The subterms without the hole may be typed with the
rules `eq-effect`: equality at a type satisfies the laws that are not laws of threads
(`sat_ofTEq_inner`) and keeps the predicates of effects (`keepsEff_ofTEq`). -/
theorem CCtxDer.teqAt_plug {R : CRule → Prop} {r r' : CTm T Γ' l' .reg}
    (he : TEqAt L' r r' P') {C : CCtx T Γ' l' Γ l .reg}
    (hC : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) : TEqAt L (C.plug r) (C.plug r') P :=
  CCtxDer.proof_teqAt_plug hE hI hW1 hL hLP hSg hW2 hAx he hC

end Ctx

section CtxExits

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hLP : ∀ p : Part 𝔸 W T.Fml, LocksPrecise T.sem p)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hLP hSg

/-- **Two regions equal at a type have the same exits in every typed context** whose subterms
without the hole are valid: from each state of the precondition of the context, the scheduler has
the same outcomes of the runs that exit on `C[r]` and `C[r']`, and no run of either faults. -/
theorem CCtxDer.exits_eq_of_teqAt_of {R : CRule → Prop}
    (hV : ∀ j, CDerOn Sg 𝓔 Ax R j → j.Safe) {r r' : CTm T Γ' l' .reg}
    (he : TEqAt L' r r' P') {C : CCtx T Γ' l' Γ l .reg}
    (hC : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (∀ x, I.Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r).den γ)))) w x ↔
        I.Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r').den γ)))) w x) ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  (CCtxDer.teqAt_of hE hI hW1 hL hLP hSg hV he hC).exits_eq hE hI hW1 hL γ hp hj

variable (hW2 : NomSepAlg.W2 𝔸 W)
  (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hW2 hAx

/-- **Two regions equal at a type have the same exits in every context typed with any rules**,
the rules `eq-effect` too, if the two sides of each axiom are equal at the type when they are
valid.  There is no derivation of an equation here. -/
theorem CCtxDer.exits_eq_of_teqAt {R : CRule → Prop} {r r' : CTm T Γ' l' .reg}
    (he : TEqAt L' r r' P') {C : CCtx T Γ' l' Γ l .reg}
    (hC : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (∀ x, I.Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r).den γ)))) w x ↔
        I.Mt.withSched.ExitsTo (run (St.init (Tree.forget ((C.plug r').den γ)))) w x) ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  (CCtxDer.teqAt_plug hE hI hW1 hL hLP hSg hW2 hAx he hC).exits_eq hE hI hW1 hL γ hp hj

/-- **And the same `out`, for programs of a bounded depth of thread nodes**: if the denotations of
`C[r]` and `C[r']` at `γ` are cut at a depth `k`, the scheduler has the same `out` on the two, and it
is not a fault. -/
theorem CCtxDer.out_eq_of_teqAt_of_depth {R : CRule → Prop} {r r' : CTm T Γ' l' .reg}
    (he : TEqAt L' r r' P') {C : CCtx T Γ' l' Γ l .reg}
    (hC : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {k : ℕ}
    (hk : Tree.trunc k ((C.plug r).den γ) = (C.plug r).den γ)
    (hk' : Tree.trunc k ((C.plug r').den γ) = (C.plug r').den γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  (CCtxDer.teqAt_plug hE hI hW1 hL hLP hSg hW2 hAx he hC).out_eq_of_depth hE hI hW1 hL γ hk hk'
    hp hj

end CtxExits

end Ref

end SSA
