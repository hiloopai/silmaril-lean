module

public import Silmaril.SSA.RAStandardOrder.Context.Defs
public import Silmaril.SSA.RunContexts.Thms
public import Silmaril.SSA.Refinement.ClosedOverPlus.Closed

/-! Compare the same closing test on Neel Krishnaswami's SC and RA machines. -/

public section

namespace SSA.RAStandardOrder.Proofs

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

variable (hf : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))
include hf

/-- Substitution gives SC validity for the actual main, hence no reachable RA
fault and agreement on exits, divergence and possible blocking. -/
theorem holed (hr : Fill.HasRuns M sem ty s r)
    (ctx : HoledRuns M sem ty Φ Q (fun _ => ∅) D (h, emp)) (hd : s ⊆ D) (hc : R.CurAt V h m) :
    ¬ RPoolFaults R.MR (St.init (Φ r).forget, Views.init V) m ∧
      closed R (Φ r) V m = M.withSched.outPlus (run (St.init (Φ r).forget)) (R.erase m) :=
  let v := ctx.validRuns R.sc_w1 (fun a => (R.sc_localAct a).persAct) R.sc_equivariant
    R.sc_noInvent hf hr hd
  ⟨Refinement.ClosedOver.not_faults v hc, Refinement.ClosedOverPlus.of_validRuns v hc⟩

theorem ctxLe_iff : CtxLe R sem ty s r r' ↔ RunContexts.CtxLe M sem ty s r r' := by
  constructor
  · intro a
    refine ⟨a.left, a.right, ?_⟩
    intro X _ Φ Q D h f w ctx hd hj
    have sub : Sub h (R.erase (R.lift w)) := by rw [R.erase_lift]; exact Sub.of_join_left hj
    have hc := R.curAt_of_whole (R.cur_lift w) sub
    have le := a.test ctx hd hc
    rwa [(holed R hf a.left ctx hd hc).2, (holed R hf a.right ctx hd hc).2, R.erase_lift] at le
  · intro a
    refine ⟨a.left, a.right, ?_⟩
    intro X _ Φ Q D h V m ctx hd hc
    rw [(holed R hf a.left ctx hd hc).2, (holed R hf a.right ctx hd hc).2]
    obtain ⟨f, hj⟩ := hc.sub_erase
    exact a.test ctx hd (join_comm hj)

end SSA.RAStandardOrder.Proofs

namespace SSA.RAStandardOrder.Proofs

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
    CtxEq R T.sem (regTy L' P') ∅ (regFill r) (regFill u) ↔ (scRuns T).ValidReg L' r P' := by
  refine ⟨fun h => regFill_hasRuns_iff.mp h.1.left, fun v => ?_⟩
  have restricted : PoolRelRuns.Reg L r u P' := fun γ q hq => eq γ q (sub γ hq)
  have vu := SafeRel.ValidReg.sub_le (scRuns_sub_leRet R.sc_w1) restricted.symm.le v
  have both := RunContexts.ctxEq R.sc_w1 (fun a => (R.sc_localAct a).persAct)
    R.sc_equivariant R.sc_noInvent T.sem_smul h0 v.has_runs vu.has_runs
    (fun k γ D p hd hg hp hq =>
      ⟨restricted.le.leR_runs k γ D p hd hg hp hq, restricted.symm.le.leR_runs k γ D p hd hg hp hq⟩)
  exact ⟨(ctxLe_iff R T.sem_smul).2 both.1, (ctxLe_iff R T.sem_smul).2 both.2⟩

end SSA.RAStandardOrder.Proofs
