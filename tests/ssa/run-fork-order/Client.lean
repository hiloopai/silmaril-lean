module

import Silmaril.SSA.RunForkOrder.Thms
import Silmaril.SSA.RunContexts.Thms
import Silmaril.SSA.KrishnaswamiDesignations.Std.Example.Thms
import Silmaril.SSA.KrishnaswamiDesignations.Std.HeapAlongSteps.Thms
import Silmaril.SSA.KrishnaswamiDesignations.Std.AxAgree.Thms

/-! # Serializing Neel Krishnaswami's child that writes an owned cell -/

namespace SSA.RunForkOrder.Example

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open scoped ProdAlg
noncomputable section

private abbrev T := thr ℕ

-- Eleven author theorems and the three fork laws discharge the entire record.
private theorem laws : SSA.Ref.PoolThreadLawsRuns T (eff ℕ) :=
  SSA.Ref.poolThreadLawsRuns SSA.Std.equivariantD16 Heap.w1 stdForkLaws

local instance : SepAlg (Part ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ
local instance : SepAlg (LPart ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ
private abbrev Γ : Ctx SSA.Std.sigD16 := [Ty.base SSA.Std.SBase.loc]
private abbrev k : SSA.Std.sigD16.LTy := .arr .unit
private abbrev P : FmlIn T Γ := cellF .z 0
private abbrev Q : FmlIn T Γ := cellF .z 1
private abbrev F : CAssn T Γ := Designated.Ref.obsA T Γ 0 ∅
private abbrev pre : CAssn T Γ := P.assn.star F
private abbrev L : LTyR T.parts Γ k :=
  .arr .unit ((Designated.Ref.obsA T (.unit :: Γ) 0 ∅).star Q.wk.assn) Fx.one

private abbrev ret {Δ : Ctx SSA.Std.sigD16} {ξ : Comp Δ} : CTm T Δ ξ k .reg :=
  .app .stoup .unit

private def par : CTm T Γ (Comp.all9BA Γ) k .reg :=
  .fork P Q child1 (.slet (.lam (.join (.var (.s .z)) (ret.ren MRen.wkC.liftC))) ret.wk)

private def serial : CTm T Γ (Comp.all9BA Γ) k .reg :=
  .slet (.lam (CTm.wk (.slet (.lam ret) ret))) child1

private theorem write : CValidRegT L child1 (F.star P.assn) :=
  (Designated.Ref.CDerOn.valid_std SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1
    SSA.Std.localActD16 specs_valid (eff_actValid ℕ) (fun h => h.1 rfl) (fun h => h.2 rfl)
    (child1_der (Ax := fun _ _ _ _ => False) .tot)).1

private theorem typed : (scRuns T).ValidReg L child1 (F.star P.assn) :=
  fun γ => scPart_validAt_runs (scTot_forget (write γ))

private theorem serial_den (γ : (model ℕ).env Γ) :
    serial.den γ = child1.den γ := by
  rw [serial, den_firstFork]
  change Tree.bind (child1.den γ) (fun _ => Tree.bind (Tree.ret PUnit.unit)
    (fun _ => Tree.ret PUnit.unit)) = _
  rw [Tree.ret_bind]
  exact Tree.bind_ret _

private theorem sequential : (scRuns T).ValidReg L serial pre := by
  rintro γ q ⟨u, f, hu, hf, hj⟩ D hg hp
  rw [serial_den]
  exact typed γ q ⟨f, u, hf, hu, join_comm hj⟩ D hg hp

private def joined : CTm T Γ (Comp.all9BA Γ) k .reg := .fork P Q child1 (.join (.var .z) ret.wk)

private theorem concurrent : (scRuns T).ValidReg L joined pre := by
  apply SafeRel.ValidReg.fork (φ := Fx.one)
    (scRuns_fork SSA.Std.equivariantD16 Heap.w1 SSA.Std.noInventD16 SSA.Std.localActD16)
    (fun _ _ => thr_precise _)
  · intro γ q h D hg hp
    refine (typed γ q h.1 D hg hp).conseq ?_ (fun _ => subset_rfl)
    rintro _ ⟨_, _⟩ ⟨O, u, f, hu, hf, hj⟩
    exact ⟨O, u, f, ⟨hu.1, by rw [hu.2]; intro bad; cases bad⟩, hf, hj⟩
  · apply SafeRel.ValidReg.join
      (scRuns_join SSA.Std.equivariantD16 Heap.w1 SSA.Std.noInventD16 SSA.Std.localActD16)
    rintro γ q ⟨u, f, hu, hf, hj⟩ D hg hp
    apply scRuns_ret
    · change supp (PUnit.unit : PUnit.{1}) ⊆ D
      rw [SSA.Std.supp_punit]
      exact Finset.empty_subset _
    · exact hp
    · exact ⟨f, u, hf, hu, join_comm hj⟩

private theorem par_den (γ : (model ℕ).env Γ) : par.den γ = joined.den γ := by
  rw [par, joined, den_forkFirst, den_forkJoin]
  congr 1
  funext a
  cases a with
  | inl a => exact Tree.ret_bind _ _
  | inr a => rw [Tree.stopT_eq]; rfl

private theorem parallel : (scRuns T).ValidReg L par pre := by
  intro γ q h D hg hp
  rw [par_den]
  exact concurrent γ q h D hg hp

private theorem equation : PoolRelRuns.Reg L par serial pre :=
  forkFirst SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
    not_blocked P Q ret ret trivial (Assn.isPure_ceil pre) (Assn.entails_ceil pre)
    (fun γ q h => write γ q h.1) parallel sequential

private theorem contextual :
    RunContexts.CtxEq (model ℕ).Mt T.sem (regTy L pre) ∅ (regFill par) (regFill serial) :=
  RunContexts.regionEq SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
    not_blocked equation

private def env (l : ℕ) : (model ℕ).env Γ := (.unit, l)
private def own (l : ℕ) : Part ℕ (Heap ℕ) T.Fml := SSA.Std.statePart (Heap.single l (.num 0))

private theorem initial (l : ℕ) : (own l, Obs.obs 0 ∅) ∈ pre.sat (env l) := by
  refine ⟨(own l, Obs.none), (emp, Obs.obs 0 ∅), ⟨?_, rfl⟩, ⟨rfl, rfl⟩,
    join_emp _, Obs.join_none_left _⟩
  apply SSA.Std.Body.mem_sem_pt.mpr
  rw [Designated.SC.Std.val_var_z, val_numT]
  rfl

private theorem atCell (l : ℕ) :
    Pool.EquivRet (model ℕ).Mt T.sem (supp (env l) ∪ supp (own l))
      (par.den (env l)) (child1.den (env l)) (own l) := by
  have e := equation (env l) _ (initial l) (supp (env l) ∪ supp (own l))
    Finset.subset_union_left Finset.subset_union_right
  rw [serial_den] at e
  exact e.2.2

private theorem framed (l : ℕ) {f w : Heap ℕ} (hj : Join (Heap.single l (.num 0)) f w) :
    (model ℕ).Mt.withSched.outPlus (run (St.init (par.den (env l)).forget)) w =
      (model ℕ).Mt.withSched.outPlus (run (St.init (child1.den (env l)).forget)) w ∧
    ¬ (model ℕ).Mt.withSched.Faults (run (St.init (par.den (env l)).forget)) w :=
  Pool.EquivRet.outPlus_closed_runs mt_equivariant mt_noInvent mt_not_blocked (atCell l) hj

-- Take the write step in the single-threaded scheduler.
open Machine in
private theorem written (l : ℕ) {w : Heap ℕ} (hl : l ∈ w.dom) :
    (model ℕ).Mt.withSched.Exits (run (St.init (child1.den (env l)).forget))
      w ∅ PUnit.unit (w.set l (.num 1)) := by
  let σ := St.init (child1.den (env l)).forget
  have ht := St.tree_init_main ⟨_, Tree.forget_supports ((child1 (𝔸 := ℕ)).supports_den (env l))⟩
  have hn : (child1.den (env l)).forget = Tree.node
      (⟨.inl (.inl SSA.Std.SEOpD16.write), (l, Val.num 1)⟩ : (thrSig ℕ (model ℕ).sig).Act)
      (fun _ => Tree.ret PUnit.unit) := by
    rw [child1, den_op]
    have value : (model ℕ).val (Tm.pair (.var .z) (SSA.Std.numTD16 1) :
        Tm SSA.Std.sigD16 .pure (Comp.all9BA Γ).ctx _).lg (env l) = (l, Val.num 1) := by
      lg_simp
      rw [Designated.SC.Std.val_pair, Designated.SC.Std.val_var_z, val_numT]
      rfl
    rw [value]
    change (Tree.bind (Tree.thrF (Fml := T.Fml) (Tree.op (writeA l (.num 1)))) Tree.ret).forget = _
    rw [Tree.bind_ret, Tree.forget_thrF, Tree.op, Tree.thr_node]
    congr 1
    exact funext fun _ => Tree.thr_ret _
  have step : (model ℕ).Mt.ActStep (writeA l (.num 1)) w ∅ PUnit.unit (w.set l (.num 1)) := by
    refine ⟨_, (mt_step (𝔸 := ℕ) .write (l, .num 1) w).trans
      ((SSA.Std.step_writeD16 _ _ w).trans (ite_eq_left hl)), rfl, Finset.empty_subset _,
      Finset.disjoint_empty_left _⟩
  have hs := PoolStep.base (ht.trans (congrArg some hn)) step (Finset.disjoint_empty_left _)
  have hd : (σ.setTree Thr.main (Tree.ret PUnit.unit)).Done PUnit.unit := by
    refine ⟨?_, fun _ _ h => ?_⟩
    · exact Tree.fs_val (s := ∅) (fun π _ => Tree.smul_ret π _)
    · change FMap.empty.val _ = some _ at h
      cases h
  have ex := PoolExits.step hs (.done hd)
  rw [Finset.union_empty] at ex
  exact exits_of_poolExits ex

-- Transport the positive nominal outcome. The fork id is private.
private theorem reachable (l : ℕ) {f w : Heap ℕ} (hj : Join (Heap.single l (.num 0)) f w) :
    (model ℕ).Mt.withSched.ExitsTo (run (St.init (par.den (env l)).forget))
      w (Res.mk ∅ (PUnit.unit, w.set l (.num 1))) := by
  obtain ⟨eq, safe⟩ := Pool.EquivRet.out_closed_runs mt_equivariant mt_noInvent (atCell l) hj
  apply (((Machine.out_eq_iff.mp eq).2 safe).1 _).mpr
  exact ⟨_, _, _, written l (mem_dom_left hj (by simp)), rfl⟩

end
end SSA.RunForkOrder.Example
