module

import Silmaril.SSA.StageValid.Feedback.Thms
import Silmaril.SSA.KrishnaswamiDec16.Std.HeapAlongSteps.Thms
import Silmaril.SSA.KrishnaswamiDec16.Std.Thr.Thms
import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms
import Silmaril.SSA.KrishnaswamiPEKnown.Thread.PoolSidesPEGiven.Thms
import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidFork.Thms
import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolValidNode.Thms
import all tests.ssa.«stage-link».Binding
import all tests.ssa.«stage-link».Suffix

/-! A principal returns the handle of a live child. Collect its result
while the child is still in the round. Neel Krishnaswami's standard SC heap. -/

namespace SSA.Pool.StageValid.Client.Fork

open SSA.Pool.StageLink.Binding
open SSA.Pool.StageLink.Binding renaming body → original
open SSA.Pool.StageLink (Apart Rs)

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open scoped Pointwise ProdAlg
noncomputable section

local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

abbrev φ : Std.Fml ℕ := ⟨.emp, 0⟩
abbrev handle := hdl (Heap ℕ) 1 φ
abbrev answer : Z := .inr ()
abbrev parent : Code Z := Tree.ret answer
abbrev launch (c : Code Z) : Code Z :=
  Tree.node ⟨.inr .fork, (φ, φ)⟩ (Sum.elim (fun _ => parent) (fun _ => c))
abbrev pool (c : Code Z) := Cfg.one Tbl.nil 0 (launch c) (emp : R) none
abbrev raised (c : Code Z) :=
  ((((pool c).setThr 1 c emp).withTbl (Tbl.nil.thIns 1 (φ, .running))).setThr
    0 parent handle).setTok 1 φ
abbrev out (c : Code Z) := ((raised c).dropThr 0).putOut 0 answer handle
abbrev rest (c : Code Z) := ((out c).dropOut 0).dropTok 0
abbrev names : Finset ℕ := D ∪ {1}
abbrev RunState := Finset ℕ × Cfg ℕ S (Heap ℕ) (Std.Fml ℕ) Z × L.Q
abbrev entry (c : Code Z) : RunState := (D, pool c, .inl before)
abbrev ready (c : Code Z) : RunState := (names, out c, .inl before)

private theorem launchSup {d : Finset ℕ} {c : Code Z} (fixed : ∀ π : FinPerm ℕ, π • c = c) :
    Supports (↑d : Set ℕ) (launch c) := by
  intro π _
  erw [launch, Tree.smul_node_mk]
  refine congrArg _ (funext ?_)
  rintro (a | u)
  · exact Tree.smul_ret π _
  · exact fixed π

private theorem empty : emp ∈ Std.Fml.sem φ := Std.Body.mem_sem_emp.mpr rfl

abbrev value : Val ℕ := .num 7
abbrev alloc := Std.allocAD16 value
abbrev child : Code Z := Tree.node ⟨.inl alloc.kind, value⟩ (fun _ => ⊥)

private theorem fixed (π : FinPerm ℕ) : π • child = child := by
  erw [child, Tree.smul_node_mk]
  exact congrArg _ (funext (fun _ => Tree.smul_bot π))

private theorem allocSafe (w : Heap ℕ) : M.step alloc w ≠ none := by
  erw [Std.mt_stepD16]
  rw [Std.step_allocD16]
  exact Option.some_ne_none _

private theorem validChild (s : Finset ℕ) (p : R) :
    ValidRuns M Std.Fml.sem (fun _ => ∅) (fun _ => Std.Fml.sem φ) s child p := by
  have h := laws.back
  refine ValidRuns.base h.w1 h.pers h.equiv h.noInv h.semEq
    (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl) (fun π _ => fixed π) ?_
  intro g w join
  refine ⟨allocSafe w, ?_⟩
  rintro A b w' ⟨O, eq, mem, sub, off⟩ _
  have disj : Disjoint A (supp (𝔸 := ℕ) alloc) := by
    erw [Std.supp_allocAD16, Val.supp_num]
    exact Finset.disjoint_empty_right _
  obtain ⟨_, split⟩ := (h.pers alloc).frame (allocSafe _) join eq mem sub disj off
  exact ⟨_, split, ValidRuns.bot _ _ _ _⟩

abbrev post (_ : Finset ℕ) : Set (Unit × R) := Set.univ

private theorem round (s : Finset ℕ) (p : R) :
    ValidRuns M Std.Fml.sem (fun K => sumPost Set.univ (post K)) (fun _ => ∅) s (launch child) p := by
  have h := laws.back
  refine ValidRuns.fork h.w1 h.pers h.equiv h.noInv h.semEq (launchSup fixed)
    (Std.precise φ) ⟨emp, p, empty, join_comm (join_emp p)⟩ ?_ ?_
  · exact fun _ _ _ _ _ _ => validChild _ _
  · exact fun _ _ _ _ _ _ _ _ => ValidRuns.ret (fun π _ => Tree.smul_ret π _) (fun _ _ => True.intro)

private theorem start : Start L D Tbl.nil 0 emp none (.inl before) :=
  ⟨pre.known.env, Finset.mem_singleton_self _, Tbl.supports_nil, by simp [supp_emp],
    (fun _ e => nomatch e), pre.known.state⟩

private theorem part : L.part (.inl before) = emp := LzSt.shown_start _ _ _

private theorem fits (c : Code Z) : FitsAt Std.Fml.sem (pool c) emp emp := fitsAt_one (join_emp emp)

private theorem spawn (c : Code Z) : Step M Std.Fml.sem (pool c) emp 0 {1} {1} (raised c) := by
  have ht : (pool c).pool.val 0 = some (launch c, emp) := FMap.val_single_self ..
  exact Step.fork ht (Std.precise φ) empty (join_emp emp) (by simp [pool, Cfg.one])
    (Finset.notMem_empty _) (.fork _ _ (FMap.val_empty 1) (join_comm (join_emp _)))
    (fits c).prod (Finset.notMem_empty _)

private theorem returnedHandle (c : Code Z) :
    (sys M Std.Fml.sem L).Reach (entry c) (ready c) := by
  have fork : (sys M Std.Fml.sem L).step (entry c)
      (D ∪ {1} ∪ supp (emp : Heap ℕ), raised c, .inl before) :=
    EStep.mk (part.symm ▸ fits c) (part.symm ▸ spawn c) fresh
  simp only [supp_emp, Finset.union_empty] at fork
  have h : (raised c).pool.val 0 = some (parent, handle) := FMap.val_insert_self ..
  obtain ⟨w, hw, eq⟩ := (spawn c).fitsAt_fst (fits c) (by
    intro k v κ r ht
    have he : (pool c).pool.val 0 = some (launch c, emp) := FMap.val_single_self ..
    have tree := congrArg Prod.fst (Option.some.inj (he.symm.trans ht))
    cases Tree.node_act_inj tree)
  have ret : (sys M Std.Fml.sem L).step (names, raised c, .inl before)
      (names ∪ ∅ ∪ supp w.1, out c, .inl before) :=
    EStep.mk (part.symm ▸ hw) (.ret h) (Finset.disjoint_empty_left _)
  change w.1 = (emp : Heap ℕ) at eq
  rw [eq, supp_emp, Finset.union_empty, Finset.union_empty] at ret
  exact (Relation.ReflTransGen.single (.inl fork)).tail (.inl ret)

private theorem beforeCollection {c : Code Z} (sup : Supports (↑D : Set ℕ) (launch c)) :
    PreStart M Std.Fml.sem E ∅ (Rs ∅ J original read) F names (out c) emp old D := by
  have known := Known.reach Heap.w1 (returnedHandle c) (start.known sup)
  obtain ⟨w, hw⟩ := SSA.Veacde6ef.SC.Pool.sys_reach_fits (returnedHandle c) ⟨_, part.symm ▸ fits c⟩
  exact { pre with
    known := known
    seen := ⟨Finset.subset_union_left, pre.seen.2⟩
    conf := ⟨_, known.pool, Finset.disjoint_empty_right _⟩
    outThr := hw.out.symm
    libThr := Finset.disjoint_empty_left _
    libTok := Finset.disjoint_empty_right _
    libPrivThr := Finset.disjoint_empty_left _
    oldTok := fun _ _ => Finset.disjoint_empty_right _ }

abbrev make : Finset ℕ := {2}
abbrev take : MvLbl ℕ (Heap ℕ) (Std.Fml ℕ) Z := .cont 0 answer handle none
abbrev next := (old.pool.setThr 0 (Tree.ret (.name 2)) handle).putTok 0 none
abbrev last : LzSt ℕ S (Heap ℕ) (Std.Fml ℕ) Y lib.Q :=
  ⟨next, handle, old, ∅ ∪ make, ∅, [], D ∪ make ∪ take.names, emp⟩
abbrev taken (c : Code Z) : RunState := (names ∪ make, rest c, .inl last)

private theorem follow : LzThr M Std.Fml.sem lib ∅ (Rs ∅ J original read) before make make take last := by
  have allowed := (Rs.inr_iff (p := handle) hc ht hj ()).mpr ⟨2, True.intro, rfl, (exit 2).symm⟩
  refine LzThr.resume (by simp) (by simp) allowed ?_ ?_
  · intro s _ _ π hπ
    rw [Tree.smul_ret]
    exact congrArg (fun a => Tree.ret (Val.name a)) (hπ 2 (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_singleton_self 2))))
  · change BigJoin (next.part (SSA.SC.Pool.stripTok ∅ (emp : R))) next.slots handle
    rw [SSA.SC.Pool.stripTok_empty]
    have slots : next.slots = {.thr 0, .rest, .env} := by
      ext s
      simp [next, Cfg.slots, Cfg.setThr, Cfg.putTok, old, SSA.SC.Pool.LibSt.start, Tbl.nil]
      tauto
    rw [slots]
    refine .insert (by simp) (.insert (by simp) (BigJoin.singleton _ _) (join_emp emp)) ?_
    rw [Cfg.part_thr_of (FMap.val_insert_self ..)]
    exact join_emp _

private theorem visible : LzSt.shown last = handle := by
  change SSA.SC.Pool.markHeld (∅ \ ∅) (SSA.SC.Pool.stripTok ∅ handle) = handle
  rw [Finset.sdiff_empty, SSA.SC.Pool.stripTok_empty, SSA.SC.Pool.markHeld_empty]

private theorem takeHandle (c : Code Z) :
    Move Std.Fml.sem (out c) emp take (rest c) (LzSt.shown last) := by
  rw [visible]
  have tok : (out c).tok.val 0 = none := by
    change (FMap.empty.insert 1 φ).val 0 = none
    rw [FMap.val_insert_of_ne _ (by decide : 0 ≠ 1)]
    rfl
  have token : (out c).tokPart 0 = emp := by
    unfold Cfg.tokPart
    rw [tok]
    rfl
  unfold take
  rw [← tok]
  exact Move.cont (FMap.val_insert_self ..) (token.symm ▸ join_emp handle) (join_comm (join_emp _))

private theorem untouched (c : Code Z) : (rest c).pool.val 1 = some (c, emp) := by
  simp [rest, out, raised, Cfg.dropTok, Cfg.dropOut, Cfg.putOut, Cfg.dropThr,
    Cfg.setTok, Cfg.setThr, Cfg.withTbl]

private theorem reserved {c : Code Z} {w : R}
    (h : PreStart M Std.Fml.sem E ∅ (Rs ∅ J original read) F names (out c) emp old D)
    (fit : FitsAt Std.Fml.sem (out c) emp w) : names ∪ make ∪ supp w.1 = names ∪ make :=
  Finset.union_eq_left.mpr ((StageValid.whole_subset h fit).trans Finset.subset_union_left)

private theorem collection {c : Code Z} (sup : Supports (↑D : Set ℕ) (launch c)) :
    (sys M Std.Fml.sem L).move (ready c) false (taken c) := by
  have h := beforeCollection sup
  obtain ⟨w, hw⟩ := SSA.Veacde6ef.SC.Pool.sys_reach_fits (returnedHandle c) ⟨_, part.symm ▸ fits c⟩
  have f : FitsAt Std.Fml.sem (out c) emp w := part ▸ hw
  have mv := StageValid.cont_move h f follow (takeHandle c) (by decide)
  rw [reserved h f] at mv
  exact mv

/-- After collection the child can allocate outside the enlarged reservation.
Every state subsequently reachable in this system satisfies both suffix premises. -/
theorem survivingChild :
    (sys M Std.Fml.sem L).Reach (entry child) (taken child) ∧
    (rest child).pool.val 1 = some (child, emp) ∧
    (∃ v r, (sys M Std.Fml.sem L).step (taken child) v ∧ v.2.1.pool.val 1 = some (⊥, r)) ∧
    ∀ v, (sys M Std.Fml.sem L).Reach (taken child) v →
      v.2.1.out = FMap.empty ∧ SafeActs M v.2.1 := by
  have good := round D emp
  have rt := returnedHandle child
  have full := rt.tail (.inr ⟨false, collection good.sup⟩)
  have init := good.valid Heap.w1 subset_rfl start (stopOk_empty _) ⟨_, part.symm ▸ fits _⟩
  have h := beforeCollection good.sup
  obtain ⟨w, hw⟩ := (init.reach rt).here.1.fits
  have f : FitsAt Std.Fml.sem (out child) emp w := part ▸ hw
  obtain ⟨_, _, _, safe⟩ := StageValid.suffix (init.reach rt) h f follow (takeHandle _) (by decide)
  rw [reserved h f] at safe
  have head := untouched child
  refine ⟨full, head, ?_, safe⟩
  have ok := (init.reach full).here.1
  obtain ⟨z, hz⟩ := ok.fits
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (names ∪ make ∪ supp (𝔸 := ℕ) z.1)
  have dis := Finset.disjoint_singleton_left.mpr ha
  have run : M.Step (Tree.op alloc) z.1 {a} (Tree.ret a) (z.1.set a value) :=
    Std.step_alloc_iffD16.mpr ⟨rfl, fun e => ha (Finset.mem_union_right _ e), by simp [value, Val.supp_num], rfl⟩
  have act : M.ActStep alloc z.1 {a} a (z.1.set a value) := by
    obtain ⟨O, b, ho, hb, hs, _, hd, eq⟩ := Machine.step_op_iff.mp run
    have same := Tree.ret_inj eq
    subst b
    exact ⟨O, ho, hb, hs, hd⟩
  obtain ⟨_, st, _⟩ := step_base hz head (fun e => ok.nofault ⟨_, _, _, head, e⟩)
    act (dis.mono_right Finset.subset_union_left)
  exact ⟨_, _, EStep.mk hz st dis, FMap.val_insert_self ..⟩

end
end SSA.Pool.StageValid.Client.Fork
