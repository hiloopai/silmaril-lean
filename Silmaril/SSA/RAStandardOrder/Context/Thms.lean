module

public import Silmaril.SSA.RAStandardOrder.Context.Defs
public import Silmaril.SSA.RunContexts.Thms
public import Silmaril.SSA.Refinement.ClosedOverPlus.Closed
import Silmaril.Proofs.SSA.RAStandardOrder.Context

/-! Preservation and reflection of contextual order on runs for Neel Krishnaswami's RA model. -/

public section

namespace SSA.RAStandardOrder

open Nom SepAlg Pool RAV
open Refinement.ClosedOverPlus (closed)
open scoped ProdAlg

variable {A W Mem F : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] [NomSepAlg A Mem]
  [Nominal A F] {S H : ActSig.{0}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [∀ k, Nominal A (H.Arg k)] [∀ k, Nominal A (H.Ret k)] {M : Machine A S W}
  (R : Over M Mem) {sem : F → Set (Part A W F)} {ty : HoleTy A W F H}
  {s D : Finset A} {r r' : Fill A S F H} {X : Type} [Nominal A X]
  {Φ : Fill A S F H → Tree (thrSigF A F S).R X}
  {Q : Finset A → Set (X × Part A W F)} {h : W} {V : RA.View A} {m : Mem}

/-- Observe one closing program, with arbitrary histories in the idle frame. -/
theorem CtxEq.closed {R : Over M Mem} (a : CtxEq R sem ty s r r')
    (ctx : HoledRuns M sem ty Φ Q (fun _ => ∅) D (h, emp)) (hd : s ⊆ D) (hc : R.CurAt V h m) :
    closed R (Φ r) V m = closed R (Φ r') V m :=
  (a.1.test ctx hd hc).antisymm (a.2.test ctx hd hc)

variable (hf : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))
include hf

/-- Substitution gives SC validity for the actual main, hence no reachable RA
fault and agreement on exits, divergence and possible blocking. -/
theorem holed (hr : Fill.HasRuns M sem ty s r)
    (ctx : HoledRuns M sem ty Φ Q (fun _ => ∅) D (h, emp)) (hd : s ⊆ D) (hc : R.CurAt V h m) :
    ¬ RPoolFaults R.MR (St.init (Φ r).forget, Views.init V) m ∧
      closed R (Φ r) V m = M.withSched.outPlus (run (St.init (Φ r).forget)) (R.erase m) :=
  Proofs.holed R hf hr ctx hd hc

/-- Erase each RA test for preservation. Lift the whole SC world for reflection.
Neither direction needs the base actions to be nonblocking. -/
theorem ctxLe_iff : CtxLe R sem ty s r r' ↔ RunContexts.CtxLe M sem ty s r r' :=
  Proofs.ctxLe_iff R hf

theorem ctxEq_iff : CtxEq R sem ty s r r' ↔ RunContexts.CtxEq M sem ty s r r' :=
  and_congr (ctxLe_iff R hf) (ctxLe_iff R hf)

/-- Pointwise pool refinement suffices under I0. Locks and joins can still block. -/
theorem ctxLe (h0 : ∀ a w, M.step a w ≠ some ∅)
    (a : Fill.HasRuns M sem ty s r) (b : Fill.HasRuns M sem ty s r')
    (le : Fill.LeR M sem ty s r r') : CtxLe R sem ty s r r' :=
  (ctxLe_iff R hf).2 (RunContexts.ctxLe R.sc_w1 (fun k => (R.sc_localAct k).persAct)
    R.sc_equivariant R.sc_noInvent hf h0 a b le)

end SSA.RAStandardOrder

namespace SSA.RAStandardOrder

open Designated Designated.Ref Designated.SC
open scoped ProdAlg

variable {A W Mem : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] [NomSepAlg A Mem]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}
  {T : ThrModel I.toInterpretation N} (R : RAV.Over I.Mt Mem)
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L L' : LTyR T.parts Γ l}
  {r u : CTm T Γ ξ l .reg} {P P' : CAssn T Γ}

/-- To reuse a pool equation with fewer inputs and a different output contract,
it is necessary and sufficient to type one filling on runs at that contract. -/
theorem regionEq_at_iff (h0 : ∀ a w, I.Mt.step a w ≠ some ∅)
    (eq : PoolRelRuns.Reg L r u P) (sub : ∀ γ, P'.sat γ ⊆ P.sat γ) :
    CtxEq R T.sem (regTy L' P') ∅ (regFill r) (regFill u) ↔ (scRuns T).ValidReg L' r P' :=
  Proofs.regionEq_at_iff R h0 eq sub

end SSA.RAStandardOrder
