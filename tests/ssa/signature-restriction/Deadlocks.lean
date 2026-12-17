module

import Silmaril.SSA.SignatureRestriction.Thms
import Silmaril.SSA.Refinement.ClosedOverPlus.Examples
import Silmaril.SSA.Krishnaswami9BA.Thread.UnitOut.Thms
import Silmaril.SSA.KrishnaswamiPoolOrders.Compatibility.Orders.Thms

/-! Neel Krishnaswami's N3 lock-and-join program in the two-coin language.
The target has many more instructions. The source has two copies of each base sort. -/

open SSA SSA.Designated.Ref SSA.Designated.SC
open SSA.SignatureRestriction SSA.SignatureRestriction.Coins
open SSA.Refinement.ClosedOverPlus
open scoped SSA.ProdAlg

noncomputable section

local notation "p" => restriction (B := baseDes) merge heap rfl rfl
local notation "a" => SignatureTransport.Restriction.annotations (N := thrDes) p std
local notation "R" => Viewed.restricted p (RAV.overT ℕ)

private def lockInv : FmlIn thr [] where
  «at» := (Designated.SC.Std.empR (𝔸 := ℕ)).at
  at_smul := (Designated.SC.Std.empR (𝔸 := ℕ)).at_smul
  lv := 0
  lvl_at := (Designated.SC.Std.empR (𝔸 := ℕ)).lvl_at

private def half : FmlIn thr [.base thrDes.lck] where
  «at» := (Designated.SC.Std.halfE (𝔸 := ℕ)).at
  at_smul := (Designated.SC.Std.halfE (𝔸 := ℕ)).at_smul
  lv := 1
  lvl_at := (Designated.SC.Std.halfE (𝔸 := ℕ)).lvl_at

-- The parent holds the lock while it joins a child waiting to acquire it.
private def waitCycle : CTm thr [] .nil (.arr .unit) .reg :=
  .newlock lockInv (.acquire (.var .z) (.fork half half
    (.acquire (.var .z) (.release (.var .z) (.app .stoup .unit)))
    (.join (.var .z) (.release (.var (.s .z)) (.destroy (.var (.s .z)) (.app .stoup .unit))))))

private theorem image : (a).term waitCycle = Designated.SC.Std.dlProg := rfl

private def preL : CAssn thr [] := obsA thr [] ⊤ ∅
private def result : LTyR thr.parts [] (.arr .unit) :=
  .arr .unit ((obsA thr [.unit] ⊤ ∅).star .emp) Fx.one

private theorem valid : CValidReg result waitCycle preL := by
  apply (validReg_iff (B := baseDes) (N := thrDes) merge heap rfl rfl std result waitCycle preL).mp
  exact Designated.SC.Std.dlProg_valid

private theorem blocked (V : RA.View ℕ) (m : RAV.Mem ℕ) :
    outRPlus (R).MR (St.init (Tree.forget (waitCycle.den ())), RAV.Views.init V) m = some {none} := by
  have h := Viewed.scheduled_reg (N := thrDes) p std (RAV.overT ℕ).equivariant waitCycle ()
  rw [image] at h
  exact (Viewed.Agrees.outPlus h (RAV.Views.init V) m).trans (n3 V m)

private def done : CTm thr [] .nil (.arr .unit) .reg := .app .stoup .unit

private theorem done_valid : CValidReg result done preL := by
  intro γ q hq D _ _
  apply Machine.safeD_retRev (fun π _ => Tree.smul_ret π ())
  refine ⟨∅, ?_⟩
  change (q.1, q.2.set ∅) ∈ ((obsA thr [.unit] ⊤ ∅).star .emp).sat (γ, ())
  rw [star_emp]
  exact ⟨hq.1, by rw [hq.2]; rfl⟩

local notation "e" => equivariant (B := baseDes) merge heap rfl rfl SSA.Std.equivariantD16
local notation "i" => noInvent (B := baseDes) merge heap rfl rfl SSA.Std.noInventD16

private theorem nb : ∀ x w, model.mach.step x w ≠ some ∅ :=
  (Revised.not_blocked_iff p).mpr (fun _ w => Designated.SC.Std.not_blocked _ w)

private def either := CTm.choice waitCycle done

private theorem either_valid : CValidReg result either preL := cValidReg_choice_iff.mpr ⟨valid, done_valid⟩

private theorem below : PoolOrders.SC.PoolLeAt waitCycle either preL :=
  poolLeAtR_choice_left e i Heap.w1 nb valid done

-- Allowing an immediate return preserves every observation of the waiting program.
example : CtxLe R thr.sem (regTy result preL) ∅ (regFill waitCycle) (regFill either) ∧
    CtxLe (RAV.overT ℕ) std.sem (regTy ((a).label result) ((a).assn preL)) ∅
      (regFill ((a).term waitCycle)) (regFill ((a).term either)) :=
  Revised.ra_contexts_le_plus (N := thrDes) p std (RAV.overT ℕ)
    Designated.SC.Std.not_blocked valid either_valid below

open Nom SepAlg

private def q : LPart ℕ (Heap ℕ) thr.Fml :=
  (emp (self := NomSepAlg.toSepAlg ℕ), Obs.obs ⊤ ∅)

private theorem obs_le {r u : CTm thr [] .nil (.arr .unit) .reg}
    (hr : CValidReg result r preL) (hu : CValidReg result u preL) (h : PoolLeAtR r u preL)
    (V : RA.View ℕ) (m : RAV.Mem ℕ) :
    Pool.OutLe (closed R (r.den ()) V m) (closed R (u.den ()) V m) :=
  Refinement.ClosedOverPlus.le (Model.mt_not_blocked nb)
    (h.leR hr hu () q ⟨rfl, rfl⟩ (supp (PUnit.unit : model.env []) ∪ supp q.1)
      Finset.subset_union_left Finset.subset_union_right) ((R).curAt_emp V m)

private theorem dead_only (V : RA.View ℕ) (m : RAV.Mem ℕ) :
    closed R (waitCycle.den ()) V m = some {none} := by
  erw [closed, erased, blocked, Option.map_some, Set.image_singleton, Option.map_none]

-- Both tags really occur at every input. The immediate return leaves the heap unchanged.
private theorem both_tags (V : RA.View ℕ) (m : RAV.Mem ℕ) :
    ∃ O, closed R (either.den ()) V m = some O ∧ none ∈ O ∧
      some (some (Res.mk ∅ ((), (R).erase m))) ∈ O := by
  obtain ⟨B, O, hb, ho, sub⟩ := obs_le valid either_valid below V m
  rw [dead_only, Option.some.injEq] at hb
  refine ⟨O, ho, sub (hb ▸ Set.mem_singleton _), ?_⟩
  have h := poolLeAtR_choice_right e i Heap.w1 nb waitCycle done_valid
  obtain ⟨A, O', hd, ho', sub'⟩ := obs_le done_valid either_valid h V m
  rw [Option.some.inj (ho'.symm.trans ho)] at sub'
  apply sub'
  have hv := cValidReg_validRuns done_valid () q ⟨rfl, rfl⟩
    (supp (PUnit.unit : model.env []) ∪ supp q.1) Finset.subset_union_left Finset.subset_union_right
  have hx : done.den () = Tree.ret () := rfl
  rw [of_validRuns hv ((R).curAt_emp V m), hx, Tree.forget_ret, Machine.outPlus,
    Pool.out_sched_ret (R).sc_equivariant, Option.map_some, Option.some.injEq] at hd
  exact hd ▸ Or.inl ⟨_, Set.mem_singleton _, rfl⟩

private theorem strict : ¬ PoolLeAtR either waitCycle preL := by
  intro bad
  let m : RAV.Mem ℕ := emp (self := NomSepAlg.toSepAlg ℕ)
  obtain ⟨O, ho, _, hit⟩ := both_tags .zero m
  obtain ⟨A, B, ha, hb, sub⟩ := obs_le either_valid valid bad .zero m
  rw [ho, Option.some.injEq] at ha
  rw [dead_only, Option.some.injEq] at hb
  rw [← ha, ← hb] at sub
  cases Set.mem_singleton_iff.mp (sub hit)

-- The extra target operations do not reverse the strict comparison.
example : ¬ PoolOrders.SC.PoolLeAt ((a).term either) ((a).term waitCycle) ((a).assn preL) :=
  mt (poolLeAtR_iff (B := baseDes) (N := thrDes) merge heap rfl rfl std either waitCycle preL).mp strict

example (V : RA.View ℕ) (m : RAV.Mem ℕ) :
    closed R (either.den ()) V m = closed (RAV.overT ℕ) (((a).term either).den ()) V m :=
  Viewed.ScheduledAt.closed
    (Viewed.scheduled_reg (N := thrDes) p std (RAV.overT ℕ).equivariant either ()) V m

example (w : Heap ℕ) :
    model.Mt.withSched.outPlus (run (St.init (Tree.forget (either.den ())))) w =
      heap.Mt.withSched.outPlus (run (St.init (Tree.forget (((a).term either).den ())))) w :=
  (scheduled_reg (B := baseDes) (N := thrDes) merge heap rfl rfl std SSA.Std.equivariantD16 either () w).outPlus

-- Keep the original hole interface. A target context may use the larger instruction set.
local notation "replies" => actionReplies (B := baseDes) merge heap rfl rfl
local notation "WPart" => Part ℕ (Heap ℕ) thr.Fml

example {X : Type} [Nominal ℕ X]
    {Φ : Pool.Fill ℕ heap.sig thr.Fml (regHoles model [] (.arr .unit)) →
      Tree (thrSigF ℕ thr.Fml heap.sig).R X}
    {Q : Finset ℕ → Set (X × WPart)} {Sp : Finset ℕ → Set WPart}
    {D : Finset ℕ} {z : WPart} (ctx : Pool.HoledRev heap.Mt thr.sem (regTy result preL) Φ Q Sp D z)
    (hm : Monotone Sp) :
    Pool.LeR heap.Mt thr.sem Sp D (Φ (Holes.map replies (regFill waitCycle)))
      (Φ (Holes.map replies (regFill either))) z := by
  have hr := valid.has
  have ht := either_valid.has
  have hl : Pool.Fill.LeR model.Mt thr.sem (regTy result preL) ∅ (regFill waitCycle) (regFill either) :=
    fun _ γo D v _ hg hv hp => PoolLeAtR.leR valid either_valid below γo.1 (v, γo.2) hp D
      (supp_env_subset hg) hv
  erw [threadMachine (B := baseDes) merge heap rfl rfl] at hr ht hl
  exact Holes.target_le replies Heap.w1 (Model.mt_persAct SSA.Std.localActD16 Heap.w1)
    (RAV.overT ℕ).sc_equivariant (RAV.overT ℕ).sc_noInvent thr.sem_smul hr ht hl ctx hm (Finset.empty_subset D)

end
