module

public import Silmaril.SSA.StageDemand.Heap.Defs
public import Silmaril.SSA.StageReader.Thms
public import Silmaril.SSA.StageBatch.Thms
public import Silmaril.SSA.StandardLazyBack.Heap.Thms
public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdEnvLem.Thms

/-! Independent exit obstruction on Neel Krishnaswami's standard SC heap.
The inversion of liberal moves follows `tests/ssa/stage-batch/Threshold.lean`. -/

public section
namespace SSA.Pool.StageDemand.Example.Proofs
open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.V15c66f83.SC.Pool (cfg0 cfg0_smul)
open scoped ProdAlg Pointwise
noncomputable section
attribute [local instance] partAlg

private abbrev pickup : MvLbl ℕ (Heap ℕ) (Std.Fml ℕ) Y := .cont 0 (.num 0) emp none

private theorem fixed (π : FinPerm ℕ) (h : π 0 = 0) : π • pickup = pickup := by
  unfold pickup
  rw [MvLbl.smul_cont, h, NomSepAlg.smul_emp]
  rfl

private theorem named : E.Named D := by
  refine ⟨fun π _ _ => (NomSepAlg.smul_emp π).symm, ?_, ?_, ?_, ?_⟩
  · rintro π h _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, mv⟩
    refine ⟨Finset.map_empty _, Finset.map_empty _, rfl, rfl, ?_⟩
    rcases mv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, fixed π (h 0 (by decide))⟩
    · exact .inr ⟨rfl, rfl⟩
  · exact fun _ _ _ _ _ _ h => h.1 ▸ Finset.empty_subset _
  · rintro K _ _ _ _ _ _ sub _ ⟨rfl, rfl, rfl, rfl, mv⟩
    refine ⟨fun _ _ => rfl, ?_⟩
    rcases mv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · intro π fix
      exact fixed π (fix 0 (Finset.mem_union_left _ (Finset.mem_union_left _ (sub (by decide)))))
    · exact fun _ _ => rfl
  · rintro _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, mv⟩
    rcases mv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Finset.empty_subset _

private theorem back : BackHyp M Std.Fml.sem E (id : Y → Y) Heap.dom D :=
  StandardLazyBack.backHyp named (fun _ _ => rfl)

private theorem unif : UnifHypR M Std.Fml.sem J J ∅ body body id := by
  have mono : Monotone J := fun _ _ sub _ h => ⟨h.1, h.2.trans sub⟩
  have supp : FunSupports (↑(∅ : Finset ℕ) : Set ℕ) body := fun π _ _ => Tree.smul_ret π _
  refine ⟨back.w1, back.pers, back.equiv, back.noInv, back.semEq, mono, mono, supp, supp,
    fun _ _ _ => rfl, ?_, ?_, fun _ _ _ h => h⟩ <;>
    exact fun _ _ _ _ _ _ => ValidRuns.ret (fun π _ => Tree.smul_ret π _) (fun _ _ => True.intro)

private theorem ok : Start E D Tbl.nil 0 emp none (.num 0) :=
  ⟨named, by decide, Tbl.supports_nil, by simp [supp_emp], (fun _ x => nomatch x), fun _ _ => rfl⟩

private theorem zero : Supports (↑D : Set ℕ) (0 : ℕ) := fun _ h => h 0 (by decide)
private theorem inside : (0, emp) ∈ J D := ⟨True.intro, by simp [supp_emp]⟩
private theorem supported : Supports (↑D : Set ℕ) J₀ := fun _ _ => Set.smul_set_univ
private theorem keeps : KeepsNames ∅ J₀ (id : ℕ → ℕ) := fun _ _ _ =>
  Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left

theorem assumptions : BackHyp M Std.Fml.sem E (id : Y → Y) Heap.dom D ∧
    UnifHypR M Std.Fml.sem J J ∅ body body id ∧ KeepsNames ∅ J₀ (id : ℕ → ℕ) ∧
    Supports (↑D : Set ℕ) J₀ ∧ Supports (↑D : Set ℕ) (0 : ℕ) ∧ (0, emp) ∈ J D ∧
    Start E D Tbl.nil 0 emp none (.num 0) ∧ Fits Std.Fml.sem (pool body) (E.part (.num 0)) :=
  ⟨back, unif, keeps, supported, zero, inside, ok, _, fitsAt_one (join_emp emp)⟩

theorem body_equiv (K : Finset ℕ) (a : ℕ) (p : R) :
    EquivRet M Std.Fml.sem K (Tree.bind (body a) (Tree.rmap id)) (body (id a)) p := by
  rw [body, Tree.ret_bind]
  exact EquivR.refl (ValidRuns.ret (fun π _ => Tree.smul_ret π _) (fun _ _ => True.intro))

private abbrev sent := ((pool body).dropThr 0).putOut 0 (.num 0) emp
private abbrev done := (sent.dropOut 0).dropTok 0

theorem external_inf : Infs M Std.Fml.sem E D (pool body) (.num 0) := by
  let V := sys M Std.Fml.sem E
  have fit : FitsAt Std.Fml.sem (pool body) emp emp := fitsAt_one (join_emp emp)
  have ret : (pool body).pool.val 0 = some (Tree.ret (.num 0), emp) := by
    have exit : Tree.dagger body 0 = Tree.ret (.num 0) := by
      rw [Tree.dagger_fix, body, Tree.ret_bind]
      rfl
    unfold pool
    rw [exit]
    exact FMap.val_single_self _ _
  have send : Step M Std.Fml.sem (pool body) emp 0 ∅ ∅ sent := .ret ret
  have step : V.step (D, pool body, .num 0) (D ∪ ∅ ∪ supp (emp : Heap ℕ), sent, .num 0) :=
    EStep.mk (part := E.part) (q := .num 0) fit send (Finset.disjoint_empty_left _)
  rw [supp_emp, Finset.union_empty, Finset.union_empty] at step
  obtain ⟨z, fitSent⟩ := send.fits ⟨_, fit⟩
  have mv : Move Std.Fml.sem sent emp pickup done emp :=
    Move.cont (FMap.val_insert_self ..) (join_emp emp) (join_emp emp)
  have fitDone := StageValid.cont_fits fitSent mv
  let K := D ∪ ∅ ∪ supp z.1
  have collect : V.move (D, sent, .num 0) true (K, done, .num 1) :=
    EMove.mk (part := E.part) (q := .num 0) (q' := .num 1) fitSent
      ⟨rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩ mv ⟨_, fitDone⟩ (Finset.disjoint_empty_left _)
  have tick : V.move (K, done, .num 1) true (K ∪ ∅ ∪ supp z.1, done, .num 1) :=
    EMove.mk (part := E.part) (q := .num 1) (q' := .num 1) fitDone
      ⟨rfl, rfl, rfl, rfl, .inr ⟨rfl, rfl⟩⟩ (.quiet rfl) ⟨_, fitDone⟩ (Finset.disjoint_empty_left _)
  rw [Finset.union_empty, Finset.union_eq_left.mpr (show supp z.1 ⊆ K from Finset.subset_union_right)] at tick
  refine Sys.Inf.of_reach (.step step) (Sys.Inf.of_move collect ?_)
  exact ⟨(· = _), rfl, fun _ h => ⟨_, _, h ▸ .refl _, tick, rfl⟩⟩

theorem boundary : StageReader.Next M Std.Fml.sem E Heap.dom J₀ J ∅ D body body id D
    Tbl.nil 0 0 emp none waiting 1 (D, pool body, .num 0) (pool body) :=
  StageReader.initial unif (Finset.empty_subset _) supported back subset_rfl zero inside ok
    ⟨_, fitsAt_one (join_emp emp)⟩ external_inf

private theorem exits (n : ℕ) (pos : 0 < n) :
    Tree.rounds body n 0 = Tree.ret (.inl (.num 0)) := by
  cases n with
  | zero => cases pos
  | succ n =>
    exact Tree.ret_bind (Sum.inl (Val.num 0))
      (Sum.elim (fun y => Tree.ret (.inl y)) (Tree.rounds body n))

theorem original_inf (n : ℕ) (pos : 0 < n) : Original body n := by
  obtain ⟨k, hk, all⟩ := StageBatch.eventually_inf back.w1 boundary.ready.known.start.id
    boundary.valid.loop.sound boundary.original
  unfold Original
  rw [exits n pos, ← exits k hk]
  exact all k le_rfl

theorem waits : WaitsForResult liberal (fun _ => False) {waiting} := by
  refine ⟨?_, fun _ _ h => h, ?_⟩
  · rintro w a _ rfl
    change FinPerm.swap w a • (⟨cfg0 S Y, emp, .num 0, ∅, ∅⟩ : SSA.SC.Pool.LibSt ℕ S (Heap ℕ) (Std.Fml ℕ) Y Y) = _
    rw [SSA.SC.Pool.LibSt.smul_def, cfg0_smul, NomSepAlg.smul_emp, Finset.map_empty]
    rfl
  rintro _ B N l b q' rfl (⟨thr, _⟩ | ⟨evt, _⟩) other
  · cases thr with
    | out st _ _ _ => cases st <;> contradiction
    | own st _ _ _ => exact (Finset.notMem_empty _ st.mem_pool).elim
  · obtain ⟨_, _, _, _, _⟩ := q'
    cases evt with
    | env mv _ _ _ =>
      rcases mv.2.2.2.2 with ⟨_, hit⟩ | ⟨bad, _⟩
      · exact (other _ _ _ _ hit).elim
      · cases bad
    | take _ hit _ _ _ => cases hit

theorem public_not_inf (n : ℕ) : ¬ Public n :=
  waits.not_gated_inf (by rfl) _ _

theorem not_batchProgress :
    ¬ StageReader.BatchProgress M Std.Fml.sem E Heap.dom J₀ J ∅ D body body id D 0 (D, pool body, .num 0) :=
  waits.not_batchProgress subset_rfl (.refl _) zero inside boundary rfl

end
end SSA.Pool.StageDemand.Example.Proofs
