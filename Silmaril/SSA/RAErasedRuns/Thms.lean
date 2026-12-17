module

public import Silmaril.SSA.RAErasedRuns.Judgment.Thms
public import Silmaril.SSA.Refinement.ClosedOver.Thms
public import Silmaril.SSA.Refinement.ClosedOverPlus.Closed
public import Silmaril.SSA.RunEffectOrder.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Compatibility.Thms

/-!
# RA-R1 for Neel Krishnaswami's concurrent SSA

These are independent proofs for the non-atomic machine. See
`docs/ssa/ssa-v2/comparisons/ra-erased-runs.md` for the operational interpretation.
-/

public section

namespace SSA.RAErasedRuns

open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped ProdAlg

variable {A W Mem : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] [NomSepAlg A Mem]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}
  (R : RAV.Over I.Mt Mem) {T : ThrModel I.toInterpretation N}
  {l : S.LTy} {Q : PostL T l} {s : Finset A} {c : T.Tr (I.lab l)}
  {P : Set (LPart A W T.Fml)} {o : Obs} {w : W}

/-- Start a label or region as main with no lock or thread handles.
Only its SC input and the supplied names enter the initial bound.
Use this certificate with `ClosedOver.exits_frame` for individual exits. -/
theorem runs (h : (raRuns R T).ValidAt Q s c P) (input : ((w, emp), o) ∈ P) :
    Pool.ValidRuns I.Mt T.sem (fun _ => postP Q o) (fun _ => ∅)
      (s ∪ supp ((w, emp) : Part A W T.Fml)) c (w, emp) :=
  (validAt_iff R).1 h _ input _ Finset.subset_union_left Finset.subset_union_right

/-- Every current owned start excludes reachable RA faults. Erasure gives
exactly the SC exits, possible divergence and possible blocking. -/
theorem closed (h : (raRuns R T).ValidAt Q s c P) (input : ((w, emp), o) ∈ P)
    {V : RA.View A} {m : Mem} (current : R.CurAt V w m) :
    ¬ RAV.RPoolFaults R.MR (St.init c.forget, RAV.Views.init V) m ∧
      Refinement.ClosedOverPlus.closed R c V m = I.Mt.withSched.outPlus (run (St.init c.forget)) (R.erase m) :=
  let v := runs R h input
  ⟨Refinement.ClosedOver.not_faults v current, Refinement.ClosedOverPlus.of_validRuns v current⟩

/-- Framed exits retain the idle history and return a view at least as
large as the initial view and current on the main's returned part. -/
theorem triple {Pre : Set W} (h : (raRuns R T).ValidAt Q s c P)
    (input : ∀ w ∈ Pre, ((w, emp), o) ∈ P) :
    R.PoolTripleV (St.init c.forget) (R.upPre Pre) (RAV.plusR (R.upQ (fun _ => postP Q o) ∅)) :=
  Refinement.ClosedOver.poolTripleV fun w hw => ⟨_, runs R h (input w hw)⟩

/-- The closed-region RA-T1′ post under partial validity on runs. -/
theorem run_triple {X : S.Ty} {F : CAssn T [X]} {φ : Fx} {G : CAssn T []}
    {r : CTm T [] .nil (.arr X) .reg} {Pre : Set W} (h : (raRuns R T).ValidReg (.arr X F φ) r G)
    (input : ∀ w ∈ Pre, ((w, emp), Obs.obs ⊤ ∅) ∈ G.sat PUnit.unit) :
    R.PoolTripleV (St.init (r.den PUnit.unit).forget) (R.upPre Pre)
      (RAV.plusR (R.upQ (fun _ => exitPost F (Obs.obs ⊤ ∅)) ∅)) :=
  triple R (h PUnit.unit) input

end SSA.RAErasedRuns

namespace SSA.RAErasedRuns

open Designated Designated.Ref Designated.SC Designated.SC.Std
open scoped ProdAlg

variable {A Mem : Type} [DecidableEq A] [Infinite A] [NomSepAlg A Mem]
  (R : RAV.Over (model A).Mt Mem) {K : Bool → SSA.Ref.CRuleD16 → Prop}
  {j : CJudg (thr A) (eff A)}

/-- Standard derivations need no restriction on enabled rules, including
in total mode. This uses the proved SC theorem for derivations. -/
theorem standard (d : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) K j) :
    V4b3f8f5b.Ref.CJudg.SemInOrder (safety R specs_valid) (fun _ => poolEqRuns A) j :=
  (sem_iff R specs_valid).2 (V4b3f8f5b.Ref.CJudg.SemOrder.of_single (RunEffects.Judgment.standard_semOrder d))

/-- Standard typing steps also work on arbitrary true premises. The
restoration guard on read-only strengthening applies in total mode only. -/
theorem typing_step {Ax : CAx (thr A)} {rule : SSA.Ref.CRuleD16}
    (step : RunOrder.Ref.CStep (specs A).lift (eff A) Ax
      (V4b3f8f5b.Ref.CJudg.SemInOrder (safety R specs_valid) (fun _ => poolEqRuns A)) rule j)
    (ty : j.IsTy) (inv : rule = .roInv → RunEffects.Judgment.Guard .roInv j) :
    V4b3f8f5b.Ref.CJudg.SemInOrder (safety R specs_valid) (fun _ => poolEqRuns A) j :=
  (sem_iff R specs_valid).2 (V4b3f8f5b.Ref.CJudg.SemOrder.of_single
    (RunEffects.Judgment.standard_typing_step step ty inv fun _ h =>
      V4b3f8f5b.SC.Std.semOrder_iff_single.mp ((sem_iff R specs_valid).1 h)))

open RunEffects.TotalInvariant

variable {U : Type} [NomSepAlg ℕ U] (O : RAV.Over (model ℕ).Mt U)

/-- At Krishnaswami's G1 contract the partial run relation is strictly
weaker than native threadwise safety. The strengthened assertion is inhabited. -/
theorem g1 : (raRuns O T).ValidReg target parallel start ∧ ¬ (raPart O T).ValidReg target parallel start :=
  ⟨(region_iff O).2 partialInvariant.1, fun h => not_threadwise ((raPart_validReg_sc O).1 h)⟩

/-- Changing the partial relation cannot repair unrestricted total read-only
strengthening on arbitrary semantic premises. -/
theorem not_total_inv : ¬ V4b3f8f5b.Ref.SafeRel.RoInvAtR (raTot O T) .tot :=
  fun law => not_roInvAtR (fun v e ro f φ =>
    (total_inv_iff O).1 law v (V4b3f8f5b.SC.CEffRegR.of_single e) ro f φ)

end SSA.RAErasedRuns
