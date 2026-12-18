module

import Silmaril.SSA.StageForward.Thms
import all tests.ssa.«stage-batch».Delayed
import all tests.ssa.«stage-batch».Heap
import all tests.ssa.«stage-forward».Demand.Boundary
import all tests.ssa.«stage-forward».Heap
import all tests.ssa.«stage-link».Binding

/-! Departure before the first mark, on Neel Krishnaswami's standard SC heap. -/

namespace SSA.Pool.StageForward.Client.Demand

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.Pool.StageLink.Binding (D Y S M Code R J J₀)
open SSA.V15c66f83.SC.Pool (cfg0 bigJoin_cfg0)
open StageBatch.Example (demand watch wait y result sent send collect repeated waitPart)
open scoped ProdAlg Pointwise
noncomputable section
local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

abbrev P := SSA.Vc314fd3e.SC.Pool.Env.goOn M Std.Fml.sem demand (fun _ => False) (Tree.go c)
abbrev σ := one (Tree.ret (.inl y) : Code YN)
abbrev pending := (σ.dropThr 0).putOut 0 (.inl y) emp
abbrev cleared := (pending.dropOut 0).dropTok 0
abbrev u (z : C YN) (ρ : C Y) (q : watch.Q) : RealSt S demand ℕ := (D, z, (ρ, emp, q))
abbrev u₀ := u σ (cfg0 S Y) wait
abbrev u₁ := u pending (cfg0 S Y) wait
abbrev u₂ := u cleared result wait
abbrev u₃ := u cleared sent wait
abbrev u₄ := u cleared StageBatch.Example.empty StageBatch.Example.active

private theorem resumed :
    ((cfg0 S Y : C Y).setThr 0 (Tree.go c (.inl y)) emp).putTok 0 none = result := by
  change ((cfg0 S Y : C Y).setThr 0 (Tree.ret y) emp).dropTok 0 = _
  rw [Cfg.dropTok_of_none (by rfl)]
  rfl

private theorem pendingFit : FitsAt Std.Fml.sem pending emp emp := by
  refine ⟨?_, (fit (Tree.ret (.inl y) : Code YN)).agree, (fit (Tree.ret (.inl y) : Code YN)).good,
    Finset.disjoint_empty_left _⟩
  apply SSA.V35c1ddb8.BigJoin.of_all_emp
  intro i hi
  unfold pending σ one Cfg.slots Cfg.putOut Cfg.dropThr Cfg.one Tbl.nil tokOne at hi
  simp at hi
  rcases hi with rfl | rfl | rfl <;> rfl

private theorem clearedFit : FitsAt Std.Fml.sem cleared emp emp := by
  refine ⟨?_, pendingFit.agree, pendingFit.good, Finset.disjoint_empty_left _⟩
  apply SSA.V35c1ddb8.BigJoin.of_all_emp
  intro i hi
  unfold cleared pending σ one Cfg.slots Cfg.dropTok Cfg.dropOut Cfg.putOut Cfg.dropThr Cfg.one Tbl.nil tokOne at hi
  simp at hi
  rcases hi with rfl | rfl <;> rfl

private theorem move {z z' : C YN} {ρ ρ' : C Y} {q q' : watch.Q}
    {lb : MvLbl ℕ (Heap ℕ) (Std.Fml ℕ) YN} {b : Bool}
    (fit : FitsAt Std.Fml.sem z emp emp) (fit' : FitsAt Std.Fml.sem z' emp emp)
    (obs : P.move (ρ, emp, q) ∅ ∅ lb b (ρ', emp, q'))
    (act : Move Std.Fml.sem z emp lb z' emp) :
    (sys M Std.Fml.sem P).move (u z ρ q) b (u z' ρ' q') := by
  have h : (sys M Std.Fml.sem P).move (u z ρ q) b
      (D ∪ ∅ ∪ supp (emp : Heap ℕ), z', (ρ', emp, q')) :=
    EMove.mk (part := P.part) (q := (ρ, emp, q)) (q' := (ρ', emp, q')) fit obs act
      ⟨_, fit'⟩ (Finset.disjoint_empty_left _)
  rw [supp_emp, Finset.union_empty, Finset.union_empty] at h
  exact h

private theorem exitThr : RsThr M Std.Fml.sem watch (Tree.go c) (cfg0 S Y, emp, wait) ∅ ∅
    (.cont 0 (.inl y) emp none) (result, emp, wait) := by
  rw [← resumed]
  refine .resume (Finset.notMem_empty _) (Finset.notMem_empty _) ?_
  rw [resumed, waitPart]
  exact StageBatch.Example.fits.prod

private theorem exitMove : Move Std.Fml.sem pending emp (.cont 0 (.inl y) emp none) cleared emp :=
  .cont (FMap.val_insert_self _ _ _) (join_emp _) (join_emp _)

private theorem resumeExit : (sys M Std.Fml.sem P).move u₁ false u₂ :=
  move pendingFit clearedFit (.inl ⟨exitThr, Bool.false_ne_true⟩) exitMove

private theorem restReturn : (sys M Std.Fml.sem P).move u₂ false u₃ := by
  have pr : BigJoin (sent.part (watch.part wait)) sent.slots emp := by
    rw [waitPart]
    exact StageBatch.Example.sentFit.prod
  have obs : P.move (result, emp, wait) ∅ ∅ .quiet false (sent, emp, wait) :=
    .inl ⟨.thr .quiet (.mk (.ret (FMap.val_single_self _ _)) pr), Bool.false_ne_true⟩
  exact move clearedFit clearedFit obs (.quiet rfl)

abbrev H := P.gate fun _ => False
abbrev V := sys M Std.Fml.sem H
open StagePrefix (flagged)

private theorem sentExit : V.step (flagged u₀ false) (flagged u₁ false) := by
  have h : V.step (flagged u₀ false) (D ∪ ∅ ∪ supp (emp : Heap ℕ), pending, (u₀.2.2, false)) :=
    EStep.mk (part := H.part) (M := M) (q := (u₀.2.2, false)) (z := (emp : R))
      (fit _) (.ret (FMap.val_single_self _ _)) (Finset.disjoint_empty_left _)
  rw [supp_emp, Finset.union_empty, Finset.union_empty] at h
  exact h

private theorem exitAllowed : StagePrefix.KeepsFeedback pending cleared := by
  intro t a p h
  by_cases eq : t = 0
  · subst t
    have val : pending.out.val 0 = some (.inl y, emp) := FMap.val_insert_self _ _ _
    rw [val] at h
    cases h
  · have no : pending.out.val t = none := FMap.val_insert_of_ne _ eq _
    rw [no] at h
    cases h

private theorem same : StagePrefix.KeepsFeedback cleared cleared :=
  fun _ _ _ h => FMap.mem_dom_iff.mpr ⟨_, h⟩

private theorem consume : V.move (flagged u₃ false) true (flagged u₄ true) := by
  have act : watch.move wait ∅ ∅ (.cont 0 y emp none) true StageBatch.Example.active :=
    .inr ⟨.env ⟨rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩ (fun _ e => nomatch e)
      ⟨emp, join_emp _, join_emp _⟩ (bigJoin_cfg0 _), rfl, rfl⟩
  have obs : P.move (sent, emp, wait) ∅ ∅ .quiet true
      (StageBatch.Example.empty, emp, StageBatch.Example.active) := by
    refine .inr ⟨_, .quiet, .take act (FMap.val_insert_self _ _ _) (join_emp _) ?_ ?_⟩
    · rw [waitPart, StageBatch.Example.activePart]; exact join_emp _
    · rw [StageBatch.Example.activePart]; exact StageBatch.Example.emptyFit.prod
  exact (StagePrefix.gate_move_iff (b := false)).mpr
    ⟨move clearedFit clearedFit obs (.quiet rfl), .inr (.inr same)⟩

private theorem again : V.move (flagged u₄ true) true (flagged u₄ true) := by
  let q := StageBatch.Example.active
  have act : watch.move q ∅ ∅ .quiet true q :=
    .inr ⟨.env ⟨rfl, rfl, rfl, rfl, .inr ⟨rfl, rfl⟩⟩ (fun _ e => nomatch e) rfl (bigJoin_cfg0 _), rfl, rfl⟩
  have obs : P.move u₄.2.2 ∅ ∅ .quiet true u₄.2.2 := by
    refine .inr ⟨_, .quiet, .env act (fun _ e => nomatch e) rfl ?_⟩
    rw [StageBatch.Example.activePart]
    exact StageBatch.Example.emptyFit.prod
  exact (StagePrefix.gate_move_iff (b := true)).mpr
    ⟨move clearedFit clearedFit obs (.quiet rfl), .inl rfl⟩

/-- Exit collection is unmarked. The resumed rest then returns quietly.
Only when the observer takes that result does the first mark occur. -/
theorem path :
    V.step (flagged u₀ false) (flagged u₁ false) ∧
    V.move (flagged u₁ false) false (flagged u₂ false) ∧
    V.move (flagged u₂ false) false (flagged u₃ false) ∧
    V.move (flagged u₃ false) true (flagged u₄ true) ∧ V.Inf (flagged u₄ true) := by
  have exit := (StagePrefix.gate_move_iff (b := false) (ok := fun _ => False)).mpr
    ⟨resumeExit, .inr (.inr exitAllowed)⟩
  have ret := (StagePrefix.gate_move_iff (b := false) (ok := fun _ => False)).mpr
    ⟨restReturn, .inr (.inr same)⟩
  refine ⟨sentExit, exit, ret, consume, (· = flagged u₄ true), rfl, ?_⟩
  rintro _ rfl
  exact ⟨_, _, .refl _, again, rfl⟩

/-- On this edge the destination rest has an outbox and loses the last
thread. Both guards fail, despite a marked infinite suffix. -/
theorem failedGuards :
    u₃.2.2.1.out ≠ FMap.empty ∧ u₂.2.2.1.pool ≠ FMap.empty ∧ u₃.2.2.1.pool = FMap.empty ∧
      V.Inf (flagged u₃ false) := by
  refine ⟨?_, ?_, ?_, .of_move consume path.2.2.2.2⟩
  · intro h
    have val : u₃.2.2.1.out.val 0 = some (y, emp) := FMap.val_insert_self _ _ _
    rw [h] at val
    cases val
  · intro h
    have val : u₂.2.2.1.pool.val 0 = some (Tree.ret y, emp) := FMap.val_single_self _ _
    rw [h] at val
    cases val
  · apply FMap.ext_val
    funext t
    change ((FMap.single 0 (Tree.ret y, emp)).erase 0).val t = none
    by_cases h : t = 0
    · subst t; exact FMap.val_erase_self _ _
    · rw [FMap.val_erase_of_ne _ h, FMap.val_single_of_ne h]

/-- The split weak relation itself rules out this particular endpoint. -/
theorem noEndpoint (θ : FinPerm ℕ) (bs : List (ℕ × ℕ)) (gh : BkGh ℕ)
    (x : RestSt S demand) (v : LazySt S demand ℕ) :
    ¬ SSA.Vf590ad4c.SC.Pool.FwdAtW M Std.Fml.sem demand Heap.dom D (StageLink.Rs D J c id)
      (fun _ => False) (Sum.map id id) (Tree.go c) θ bs gh x u₃ v :=
  fun h => failedGuards.1 h.restOut
theorem originalBatches (n : ℕ) (pos : 0 < n) :
    (sys M Std.Fml.sem (watch.loop M Std.Fml.sem c fun _ => False)).Inf
      (D, one (Tree.rounds c n 0), ((cfg0 S Y, watch.part wait, wait), false)) := by
  rw [batchEq n pos, waitPart]
  obtain ⟨step, exit, ret, take, inf⟩ := path
  exact Sys.Inf.of_reach (((Sys.Reach.step step).trans (.move exit)).trans (.move ret)) (.of_move take inf)

end
end SSA.Pool.StageForward.Client.Demand
