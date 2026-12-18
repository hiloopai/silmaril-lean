module

public import Silmaril.SSA.KrishnaswamiFwdEnvRest.Comparison.Join.Defs
import Silmaril.Proofs.SSA.KrishnaswamiFwdEnvRest.Comparison
import Silmaril.Proofs.SSA.KrishnaswamiFwdEnvRest.Comparison.Join.Move

/-! An independent variant of Neel Krishnaswami’s private-token objection at
aadc952f. The node is a join on a stopped thread. See
`docs/ssa/ssa-v2/krishnaswami-fwd-env-rest.md` and `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Vf0941925.SC.Pool.AfterNode

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg
open OldMake (S M sem Jr Rs own d P C D)

noncomputable section

attribute [local instance] OldMake.unitWorld OldMake.unitSep OldMake.partSep OldMake.tokSep envAction

namespace Proofs

open OldMake.Proofs (oneSupp empSupp)

private theorem libNamed : obs.Named D :=
  SSA.SC.Pool.Env.Named.liberal back.w1 back.pers back.equiv back.noInv back.semEq named
    (fun π _ _ h => invariant π _ h)

private theorem realNamed : realEnv.Named D :=
  Env.Named.resume back.w1 back.pers back.equiv back.noInv back.semEq
    (sd := ∅) (fun π _ _ => Tree.smul_bot π) (Finset.empty_subset _) libNamed
    (fun π _ _ h => invariant π _ h)

private theorem lazyNamed : lazyEnv.Named D := by
  apply SSA.Ve2a996fe.SC.Pool.Env.Named.lazy back.w1 back.pers back.equiv back.noInv back.semEq
  · intro π _ _ _ u hu
    change u = ⊥ at hu
    subst u
    exact Tree.smul_bot π
  · exact libNamed
  · exact fun π _ _ h => invariant π _ h
  · exact fun _ _ _ => rfl

private theorem h1 : 1 ∈ D := by simp [D]

private theorem hrest : Supports (↑D : Set ℕ) rest :=
  oneSupp 0 ⊥ Tree.smul_bot (by simp [D])

private theorem hzero : Supports (↑D : Set ℕ) zero := fun π _ => cfg0_smul π

private theorem hh : Supports (↑D : Set ℕ) handle := fun π hπ => handleFixed π (hπ _ h1)

private theorem htbl : Supports (↑D : Set ℕ) tbl := by
  intro π hπ
  change (⟨π • FMap.empty, π • FMap.single 1 ((), .stopped emp)⟩ : Tbl ℕ Unit Unit) = _
  rw [FMap.smul_empty, FMap.smul_single, hπ _ h1]
  change (⟨FMap.empty, FMap.single 1 ((), .stopped (π • (emp : P)))⟩ : Tbl ℕ Unit Unit) = _
  rw [NomSepAlg.smul_emp]

private theorem hi : Supports (↑D : Set ℕ) inside := by
  intro π hπ
  unfold inside
  rw [Cfg.smul_withTbl, hrest π hπ, htbl π hπ]

private theorem hr : Supports (↑D : Set ℕ) real := by
  intro π hπ
  unfold real
  rw [Cfg.smul_withTbl, hzero π hπ, htbl π hπ]

private theorem hl : Supports (↑D : Set ℕ) (lib handle) :=
  LibSt.supports_iff.2 ⟨hzero, hh, hh, Finset.empty_subset _, Finset.empty_subset _⟩

private theorem hx : Supports (↑D : Set ℕ) x :=
  LzSt.supports_iff.2 ⟨hi, hh, hl, Finset.empty_subset _, Finset.singleton_subset_iff.2 h1,
    fun _ h => (List.not_mem_nil h).elim, Finset.Subset.refl _, empSupp⟩

private theorem realKnown : Known realEnv D real (q handle) :=
  ⟨realNamed, hr, supports_pair hrest (supports_pair hh hl)⟩

private theorem lazyKnown : Known lazyEnv D zero (.inl x) :=
  ⟨lazyNamed, hzero, fun π hπ => congrArg Sum.inl (hx π hπ)⟩

private theorem inv : BackInv (Q := E.Q) sem own D ⟨∅⟩ D zero (LzSt.noFree x) handle handle where
  prodOk := prod _ _ (.inr rfl) (.inr rfl) rfl rfl rfl
  libProd := bigJoin_cfg0 _
  libFix := ⟨D, Finset.Subset.refl _, hl, Finset.Subset.refl _, Finset.disjoint_empty_right _⟩
  libThr := Finset.disjoint_empty_right _
  ownWait := Finset.disjoint_empty_right _
  tkWait := Finset.disjoint_empty_right _
  privWait := Finset.disjoint_empty_right _
  seenPool := hi
  seenProd := hh
  seenWait := Finset.empty_subset _
  seenPriv := Finset.singleton_subset_iff.2 h1
  conf := ⟨D, hzero, Finset.disjoint_empty_right _⟩
  libConf := ⟨D, hzero, hh, Finset.disjoint_empty_right _⟩
  noOwn := Finset.disjoint_empty_right _
  parkHeap := rfl
  cpLk := by intros; contradiction
  cpFree := by intros; contradiction
  deadLk _ h := (Finset.notMem_empty _ h).elim
  cpTh _ h n := (n h).elim
  deadTh _ h := (Finset.notMem_empty _ h).elim
  deadThr _ h := (Finset.notMem_empty _ h).elim
  privApart := Finset.disjoint_empty_right _
  libPrivApart := Finset.disjoint_empty_left _
  pcFree := Finset.disjoint_empty_left _
  pcD := Finset.empty_subset _
  pcApart := Finset.disjoint_empty_left _
  tokOut _ _ _ _ := Finset.disjoint_empty_right _
  tsLkOut := by intros; contradiction
  tsThOut := by intros; contradiction
  tsOld _ _ _ _ := Finset.disjoint_empty_right _
  tsEnv := Finset.disjoint_empty_right _
  privThr := Finset.disjoint_empty_right _
  parkRest := ⟨emp, join_emp _⟩
  parkLk _ h := (Finset.notMem_empty _ h).elim
  parkPriv := by change Disjoint (tkn (emp : P)) _; rw [tkn_emp]; exact Finset.disjoint_empty_left _
  bdWait _ h := (List.not_mem_nil h).elim
  tsLkOld _ _ _ _ := Finset.disjoint_empty_right _
  tsThOld _ _ _ _ := Finset.disjoint_empty_right _
  shWait := Finset.disjoint_empty_right _
  cpRun _ h n := (n h).elim
  deadRun _ h := (Finset.notMem_empty _ h).elim
  tkFree := Finset.disjoint_empty_right _
  gFree := Finset.disjoint_empty_right _
  restThr := Finset.disjoint_empty_right _
  libTok := Finset.disjoint_empty_left _
  libPrivThr := Finset.disjoint_empty_left _
  libOld := ⟨Finset.empty_subset _, Finset.disjoint_empty_right _⟩

private theorem bp : BackPool 1 zero x rest where
  pool := by rw [one_smul]; rfl
  tok := by rw [one_smul]; rfl
  out := by rw [one_smul]; rfl
  rest := by
    refine ⟨emp, emp, join_emp _, ?_, ?_⟩
    · apply SSA.V35c1ddb8.BigJoin.of_all_emp
      intro a ha
      exact ((Finset.mem_filter.1 ha).2.1 (Finset.mem_filter.1 ha).1).elim
    · rw [one_smul]
      exact join_emp _

private theorem bt : BackTbl 1 ∅ zero x inside where
  lk a := by
    rw [one_smul]
    change none = if a ∈ (∅ : Finset ℕ) ∨ a ∈ (∅ : Finset ℕ) then none else none
    simp
  th a := by
    rw [one_smul]
    change tbl.th.val a = if a ∈ ({1} : Finset ℕ) then
      (if a ∈ ({1} : Finset ℕ) ∨ a ∈ (∅ : Finset ℕ) then tbl.th.val a else none)
      else if a ∈ (∅ : Finset ℕ) ∨ a ∈ (∅ : Finset ℕ) then none else none
    by_cases ha : a = 1 <;> simp [ha]

theorem nonempty : rest.pool ≠ FMap.empty := by
  intro he
  have h := congrArg (fun m => m.val 0) he
  change some _ = none at h
  cases h

theorem related : SSA.V0ec8184a.SC.Pool.FwdAt M sem E own D Rs F id d 1 [] ⟨∅⟩ x (D, real, q handle) left where
  fixG _ _ := rfl
  names := ⟨D, Finset.Subset.refl _, hr, realKnown.state, fun _ h => h⟩
  restOut := rfl
  gKnown := Finset.Subset.refl _
  st := rfl
  env := (one_smul _ _).symm
  round := by
    rw [one_smul]
    exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
  proph := ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim,
    List.nodup_nil, fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
  every _ h := (Finset.notMem_empty _ h).elim
  rest := by rw [one_smul]; exact bp
  tbl := by rw [one_smul, one_smul]; exact bt
  restTbl := rfl
  dirty := by intros; contradiction
  dirtyTh _ _ _ h n := (n (FMap.mem_dom_of_eq_some h)).elim
  prodR := by
    change BigJoin (rest.part (obs.part (lib handle))) rest.slots handle
    rw [bare]; exact restProd _
  phase := by
    refine .inr ⟨nonempty, rfl, ?_⟩
    change BackInv (Q := E.Q) sem own D ⟨∅⟩ D zero (LzSt.noFree x) (obs.part (lib handle)) handle
    rw [bare]; exact inv
  libFree := ⟨D, hzero, hh, Finset.disjoint_empty_right _⟩
  tkFree := Finset.disjoint_empty_right _
  gFree := Finset.disjoint_empty_right _
  knownL := lazyKnown
  knownR := realKnown
  fitL := by change Fits sem zero (SSA.Ve2a996fe.SC.Pool.LzSt.shown x); rw [shown]; exact ⟨emp, emptyFit⟩
  fitR := ⟨handle, oldFit⟩

end Proofs

end
end SSA.Vf0941925.SC.Pool.AfterNode
