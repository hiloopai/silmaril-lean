module

public import Silmaril.SSA.ContextHoles.Defs
public import Silmaril.SSA.Krishnaswami.Std.EqTEqCtx.Thms
public import Silmaril.SSA.PoolBisim.Thms

/-!
# Context substitution and unbounded outcomes in Neel Krishnaswami’s concurrent SSA

New proofs for *ssa-v2*, concurrent notes P4 and T3.
The outcome statements extend `Conc/EqTEqCtx.lean` and `Std/EqTEqCtx.lean`.
See `docs/projects/ssa-context-holes.md` for the source pin and scope.
-/

public section

namespace SSA.Ref.ContextHoles

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ₀ : Ctx S} {l₀ : S.LTy}

end SSA.Ref.ContextHoles

namespace SSA
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ' Γ : Ctx S} {l' l : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
  {L : LTyR T.parts Γ l} {P : CAssn T Γ}

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
include hE hI hW1 hL

private theorem outOfTEqAt {r r' : CTm T Γ l .reg} (h : TEqAt L r r' P) (γ : I.env Γ)
    {h₀ g w : W} {o : Obs} (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ)
    (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget (r'.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r'.den γ)))) w := by
  have he : PoolEqAt r r' P := fun _ _ hm _ hD hq =>
    let e := poolBridgeT T hL hE hI hW1 (h.teq_univ hm hD hq)
    ⟨e.1.shows, e.2.shows⟩
  exact ⟨(PoolEqAt.out_eq hE hI hW1 h.valid_left h.valid_right he γ hp hj).1,
    (h.exits_eq hE hI hW1 hL γ hp hj).2⟩

variable (hLP : ∀ p : Part 𝔸 W T.Fml, LocksPrecise T.sem p)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
include hLP hSg

/-- Full scheduler outcomes in a typed context whose other subterms are sound. -/
theorem CCtxDer.out_eq_of_teqAt_of {R : CRule → Prop}
    (hV : ∀ j, CDerOn Sg 𝓔 Ax R j → j.Safe) {r r' : CTm T Γ' l' .reg}
    (he : TEqAt L' r r' P') {C : CCtx T Γ' l' Γ l .reg}
    (hC : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  outOfTEqAt hE hI hW1 hL (CCtxDer.teqAt_of hE hI hW1 hL hLP hSg hV he hC) γ hp hj

variable (hW2 : NomSepAlg.W2 𝔸 W)
  (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)
include hW2 hAx

/-- Arbitrary context rules, including `eq-effect`. Neither tree needs a depth bound. -/
theorem CCtxDer.out_eq_of_teqAt {R : CRule → Prop} {r r' : CTm T Γ' l' .reg}
    (he : TEqAt L' r r' P') {C : CCtx T Γ' l' Γ l .reg}
    (hC : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  outOfTEqAt hE hI hW1 hL (CCtxDer.teqAt_plug hE hI hW1 hL hLP hSg hW2 hAx he hC) γ hp hj

end Ref

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Γ' : Ctx sig} {l' : sig.LTy} {L' : LTyR (thr 𝔸).parts Γ' l'}
  {r r' : CTm (thr 𝔸) Γ' l' .reg} {P' : CAssn (thr 𝔸) Γ'}

/-- T3 at the standard model for an inner equation and any typed context.
Equality includes divergence, and neither side faults. -/
theorem CEq.out_ctx_std_inner {R R' : CRule → Prop}
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R (.eqReg false L' r r' P'))
    {Γ : Ctx sig} {l : sig.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {C : CCtx (thr 𝔸) Γ' l' Γ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : CCtxDer (specs 𝔸) (eff 𝔸) (ax 𝔸) R' L' P' (.reg L C P))
    (γ : (model 𝔸).env Γ) {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  Ref.outOfTEqAt equivariant noInvent Heap.w1 localAct (CEq.teqAt_ctx_std_inner h hC) γ hp hj

/-- Closed T3 with the initial obligation token. -/
theorem CEq.out_closed_ctx_std_inner {R R' : CRule → Prop}
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R (.eqReg false L' r r' P'))
    {l : sig.LTy} {L : LTyR (thr 𝔸).parts [] l} {C : CCtx (thr 𝔸) Γ' l' [] l .reg}
    {P : CAssn (thr 𝔸) []}
    (hC : CCtxDer (specs 𝔸) (eff 𝔸) (ax 𝔸) R' L' P' (.reg L C P))
    {h₀ g w : Heap 𝔸}
    (hp : (((h₀, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) (hj : Join h₀ g w) :
    (model 𝔸).Mt.withSched.out
          (run (St.init (Tree.forget ((C.plug r).den (PUnit.unit : (model 𝔸).env []))))) w =
        (model 𝔸).Mt.withSched.out
          (run (St.init (Tree.forget ((C.plug r').den (PUnit.unit : (model 𝔸).env []))))) w ∧
      ¬ (model 𝔸).Mt.withSched.Faults
          (run (St.init (Tree.forget ((C.plug r).den (PUnit.unit : (model 𝔸).env []))))) w ∧
      ¬ (model 𝔸).Mt.withSched.Faults
          (run (St.init (Tree.forget ((C.plug r').den (PUnit.unit : (model 𝔸).env []))))) w :=
  CEq.out_ctx_std_inner h hC _ hp hj

end Std
end SSA
