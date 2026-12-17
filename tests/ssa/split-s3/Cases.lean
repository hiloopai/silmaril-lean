module
import Silmaril.SSA.KrishnaswamiSplitS3.Thms
import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyFwdContLem.Thms
import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyPreKeep.Thms
import all tests.ssa.«forward-guard».Return
import all tests.ssa.«unif-forward».Examples
import all tests.ssa.«lazy-back-start».Examples

/-! Independent clients of Neel Krishnaswami’s S3 relations over his standard heap.
See NOTICES/KrishnaswamiSSA. -/
namespace SSA.Vf590ad4c.SC.Pool.Tests
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok_empty)
open _root_.SSA.V2e3b0cdc.SC.Pool.Examples
open _root_.SSA.Vc314fd3e.SC.Pool.Examples
open _root_.SSA.V4e6bef02.SC.Pool.Examples (laws)
open _root_.SSA.Ve2a996fe.SC.Pool
open scoped ProdAlg
noncomputable section
local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

abbrev observer := Ve2a996fe.SC.Pool.Env.lazyOf M sem E ∅ Rs F
abbrev lazyEntry : LazyReach.State S observer := (D, source, Sum.inl beginRest)

private theorem namedLazy : observer.Named ∅ := by
  have pers := Ref.ModelD16.mt_persAct (I := Std.modelD16 ℕ) Std.localActD16 Heap.w1
  have lib : liberal.Named ∅ :=
    SSA.SC.Pool.Env.Named.liberal Heap.w1 pers Std.mt_equivariantD16 Std.mt_noInventD16
      (Std.thrD16 ℕ).sem_smul laws.back.named (fun _ _ _ h => h)
  exact Ve2a996fe.SC.Pool.Env.Named.lazy Heap.w1 pers Std.mt_equivariantD16 Std.mt_noInventD16
    (Std.thrD16 ℕ).sem_smul (fun _ _ _ _ _ _ => trivial) lib (fun _ _ _ h => h) (fun _ _ _ => rfl)

private theorem prefixEntry : PreStart M sem E ∅ Rs F D source emp old D :=
  { pre with known := ⟨namedLazy.mono (Finset.empty_subset _), pre.known.pool, pre.known.state⟩ }

theorem entryStrong : FwdAt M sem E owns ∅ Rs F id next 1 [] ⟨∅⟩ beginRest realState lazyEntry :=
  fwdStartOk E owns ∅ Rs F id next D source source emp old D round rfl prefixEntry prefixEntry.known
    prefixEntry.libConf prefixEntry.tkFree prefixEntry.gFree (Finset.disjoint_empty_right _)
    (fun _ _ => Finset.disjoint_empty_right _) (Finset.empty_subset _) ⟨emp, fitsAt_one (join_emp emp)⟩
    rfl knownReal

theorem entryWeak : FwdAtW M sem E owns ∅ Rs F id next 1 [] ⟨∅⟩ beginRest realState lazyEntry :=
  entryStrong

open _root_.SSA.V4e6bef02.SC.Pool.Examples (enlarged returned reported fit bothReturn)

abbrev pendingNow : LazyReach.State S observer := (enlarged D, reported, lazyEntry.2.2)

/-- Both returning threads take a step at the entry. The revised S3 holds afterwards. -/
theorem returnsHere : (sys M sem realEnv).step realState returned ∧
    (sys M sem observer).step lazyEntry pendingNow ∧
    FwdAt M sem E owns ∅ Rs F id next 1 [] ⟨∅⟩ beginRest returned pendingNow := by
  have shown : observer.part lazyEntry.2.2 = emp := LzSt.shown_start (S := S) (Y := Val ℕ) emp old D
  have lazyFit : FitsAt sem source (observer.part lazyEntry.2.2) emp := by
    rw [shown]
    exact fitsAt_one (join_emp emp)
  have ret : Step M sem source (observer.part lazyEntry.2.2) 3 ∅ ∅ reported :=
    Step.ret (by simp [source, Cfg.one])
  have hr := bothReturn.1
  have hl : (sys M sem observer).step lazyEntry pendingNow :=
    EStep.mk lazyFit ret (Finset.disjoint_empty_left _)
  have start := (Ve2a996fe.SC.Pool.PreStart.step_of_free Heap.w1 Std.mt_noInventD16 prefixEntry
    (Finset.disjoint_empty_right _) hl).2
  have same : RoundPool id reported reported := by
    have h := bothReturn.2.2.round
    rw [one_smul] at h
    exact h
  exact ⟨hr, hl, fwdStartOk E owns ∅ Rs F id next _ _ _ emp old D same rfl start start.known
    start.libConf start.tkFree start.gFree (Finset.disjoint_empty_right _)
    (fun _ _ => Finset.disjoint_empty_right _) (Finset.empty_subset _) ⟨emp, fit.1⟩ rfl
    (Known.step Heap.w1 knownReal hr)⟩

-- Two distinct predicted names for a single stand-in.
abbrev pairs : List (ℕ × ℕ) := [(1,2), (1,3)]
abbrev realRest : Cfg ℕ S (Heap ℕ) (Std.Fml ℕ) (Val ℕ) :=
  Cfg.one Tbl.nil 0 (.ret (.name 3)) emp none
abbrev realDup : LazyReach.State S realEnv := (D, source, (realRest, emp, old))
abbrev lazyDup : LazyReach.State S observer := (D, source, Sum.inl x)

private theorem swapped : bdPerm pairs • rest = realRest := by
  change bdPerm pairs • Cfg.one _ _ _ _ _ = _
  rw [Cfg.smul_one, Tbl.smul_nil, Tree.smul_ret, Val.smul_name, NomSepAlg.smul_emp]
  rfl

private theorem post : BackStart M sem E owns ∅ Rs F D source x := by
  have h : LzSt.shown x = emp := LzSt.shown_of_empty rfl rfl
  refine { entry.1 with
    known := ⟨namedLazy.mono (Finset.empty_subset _), known.pool, known.state⟩
    fit := by rw [h]; exact ⟨emp, fitsAt_one (join_emp emp)⟩
    shWait := by rw [h, ← displayed]; exact entry.1.shWait }

private theorem realKnown : Known realEnv D source realDup.2.2 := by
  have hs : Supports (↑D : Set ℕ) realRest := by
    refine Cfg.supports_iff.mpr ⟨Tbl.supports_nil, FMap.supports_single (by simp [D])
      (supports_pair ?_ empKnown), FMap.supports_empty, empKnown, FMap.supports_empty⟩
    intro π h
    rw [Tree.smul_ret, Val.smul_name, h 3 (by simp [D])]
  exact ⟨knownReal.env, pre.known.pool, supports_pair hs (supports_pair empKnown oldKnown)⟩

private theorem renamed (preds : List (ℕ × ℕ)) (hs : bdPerm preds • x.pool = realRest) :
    BackPool (bdPerm preds) source x realRest ∧
      BackTbl (bdPerm preds) ∅ source x (realRest.withTbl source.toTbl) := by
  have hrest : BackPool (bdPerm preds) source x realRest := by
    have eq : bdPerm preds • x.pool = realRest := hs
    refine ⟨by rw [eq], by rw [eq], by rw [eq], emp, emp, join_emp _, BigJoin.empty, ?_⟩
    rw [NomSepAlg.smul_emp]
    exact join_emp _
  have htbl : BackTbl (bdPerm preds) ∅ source x (realRest.withTbl source.toTbl) := by
    have eq : bdPerm preds • x.pool = realRest := hs
    constructor <;> intro a <;> rw [eq] <;>
      simp [realRest, source, Cfg.one, Cfg.withTbl, Tbl.nil, part_emp]
  exact ⟨hrest, htbl⟩

/-- A related pair of occupied states with a single prediction. -/
theorem fixedKey : FwdAt M sem E owns ∅ Rs F id next 1 [(1,3)] ⟨∅⟩ x realDup lazyDup := by
  obtain ⟨hrest, htbl⟩ := renamed [(1,3)] (by
    change bdPerm ([(1,3)] : List (ℕ × ℕ)) • Cfg.one _ _ _ _ _ = _
    rw [Cfg.smul_one, Tbl.smul_nil, Tree.smul_ret, Val.smul_name, NomSepAlg.smul_emp]
    rfl)
  have hprod : BigJoin (realRest.part (liberal.part old)) realRest.slots emp := by
    change BigJoin (realRest.part (SSA.SC.Pool.stripTok ∅ (emp : R))) _ emp
    rw [stripTok_empty]
    exact (show FitsAt sem realRest emp emp from fitsAt_one (join_emp emp)).prod
  have ne : realRest.pool ≠ FMap.empty := by
    intro h
    have bad := congrArg (fun s => 0 ∈ s.dom) h
    simp [realRest, Cfg.one] at bad
  exact
    { fixG := fun _ _ => rfl
      names := ⟨D, subset_rfl, realKnown.pool, realKnown.state, fun _ h => h⟩
      restOut := rfl
      gKnown := Finset.empty_subset _
      st := rfl
      env := (one_smul _ _).symm
      round := by rw [one_smul]; exact round
      proph := by constructor <;> simp
      every := by simp
      rest := by rw [one_smul]; exact hrest
      tbl := by rw [one_smul, one_smul]; exact htbl
      restTbl := rfl
      dirty := by simp [rest, Cfg.one, Tbl.nil]
      thPriv := Finset.empty_subset _
      preFst := by decide
      prodR := hprod
      phase := Or.inr ⟨ne, rfl, post.inv laws.back⟩
      libFree := prefixEntry.libConf
      tkFree := Finset.disjoint_empty_right _
      gFree := Finset.disjoint_empty_right _
      keyFree := Finset.disjoint_empty_right _
      slotFree := fun _ _ => Finset.disjoint_empty_right _
      privTk := Finset.disjoint_empty_right _
      freeSeen := Finset.empty_subset _
      freeWait := Finset.disjoint_empty_left _
      pcFreeL := fun _ => Finset.disjoint_empty_right _
      slotPriv := fun _ _ => Finset.disjoint_empty_right _
      privLk := fun _ _ _ _ _ _ => Finset.disjoint_empty_right _
      privTh := fun _ _ _ _ => Or.inl fun _ _ => Finset.disjoint_empty_right _
      cpHeld := by simp [rest, Cfg.one, Tbl.nil]
      knownL := post.known
      knownR := realKnown
      fitL := post.fit
      fitR := ⟨emp, fitsAt_one (join_emp emp)⟩ }

/-- With the same states, the released e2a996fe relation accepts a second prediction
for the same key. Its heap clause holds because the round pools and shown parts agree. -/
theorem historicalDuplicate :
    SSA.Ve2a996fe.SC.Pool.FwdAt M sem E owns ∅ Rs F id next 1 pairs ⟨∅⟩ x realDup lazyDup := by
  obtain ⟨hrest, htbl⟩ := renamed pairs swapped
  refine { fixedKey.toFwdAtW with
    proph := by constructor <;> simp [pairs]
    every := by simp [pairs]
    rest := by rw [one_smul]; exact hrest
    tbl := by rw [one_smul, one_smul]; exact htbl
    dirty := fixedKey.dirty
    dirtyTh := by simp [rest, Cfg.one, Tbl.nil]
    heap := ?_ }
  intro _ _ er el her hel _ z hj
  rw [one_smul, one_smul] at her
  rw [show LzSt.shown x = emp from LzSt.shown_of_empty rfl rfl] at hel
  have same : er = el := BigJoin.func her hel
  exact ⟨z, same ▸ hj⟩

/-- Even the weak relation rejects those predictions. Neither example asserts reachability. -/
theorem noWeak : ¬ FwdAtW M sem E owns ∅ Rs F id next 1 pairs ⟨∅⟩ x realDup lazyDup := by
  intro h
  have hn := h.preFst
  simp [pairs] at hn
end
end SSA.Vf590ad4c.SC.Pool.Tests
