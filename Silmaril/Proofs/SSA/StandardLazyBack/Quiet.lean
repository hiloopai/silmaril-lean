module

public import Silmaril.Proofs.SSA.StandardLazyBack.Observer
import Silmaril.SSA.KrishnaswamiLazyBackOk.Thms

/-! An inhabited transfer by Neel Krishnaswami's guarded `back_inf`.
The initial invariant and concrete target below are independent Silmaril proofs. -/

public section

namespace SSA.StandardLazyBack.Proofs.Quiet

open Pool Nom SepAlg StandardLazyBack.Quiet
open V292a0645.SC.Pool (BackInvAt SafeActs PrAt LzBackT bdPerm)
open scoped ProdAlg Pointwise

attribute [local instance] StandardLazyBack.Quiet.resourceAlg

theorem fits (k : ℕ) : FitsAt sem empty ((guarded k).part (.inl rest)) emp := by
  change FitsAt sem empty rest.shown emp
  rw [rest_part]
  exact empty_fits

theorem known (k : ℕ) : Known (guarded k) D empty (.inl rest) :=
  ⟨guarded_named k, empty_supported, fun π h => congrArg Sum.inl (rest_supported π h)⟩

-- With no thread and no pending result, pool steps and continuation moves
-- are impossible. A node move can change the table but neither map.
theorem reachable (k : ℕ) {v : Finset ℕ × Config × (guarded k).Q}
    (h : (sys M sem (guarded k)).Reach (source empty) v) :
    v.2.1.out = FMap.empty ∧ SafeActs M v.2.1 := by
  have maps : v.2.1.pool = FMap.empty ∧ v.2.1.out = FMap.empty := by
    induction h with
    | refl => exact ⟨rfl, rfl⟩
    | tail _ tr ih =>
      rcases tr with step | ⟨_, move⟩
      · cases step with
        | mk _ st _ =>
          have mem := st.mem_pool
          rw [ih.1] at mem
          exact (Finset.notMem_empty _ mem).elim
      · cases move with
        | mk _ _ mv _ _ =>
          cases mv with
          | quiet => exact ih
          | node => exact ih
          | cont out _ _ => rw [ih.2] at out; cases out
  refine ⟨maps.2, ?_⟩
  intro t k' a κ p ht
  rw [maps.1] at ht
  cases ht

theorem invariant (k : ℕ) :
    BackInvAt M sem (observer k) Heap.dom D resume (source empty, ⟨∅⟩) := by
  have apart (s : Finset ℕ) : Disjoint s (∅ ∪ ∅) := by simp
  refine {
    prodOk := ?_, libProd := empty_fits.prod
    libFix := ⟨D, subset_rfl, base_supported, subset_rfl, Finset.disjoint_empty_right _⟩
    libThr := Finset.disjoint_empty_left _, ownWait := Finset.disjoint_empty_right _
    tkWait := Finset.disjoint_empty_right _, privWait := Finset.disjoint_empty_right _
    seenG := subset_rfl, seenD := subset_rfl, seenPool := empty_supported
    seenProd := fun π _ => NomSepAlg.smul_emp π, seenEnv := base_supported
    seenWait := Finset.empty_subset _, seenPriv := Finset.empty_subset _
    conf := ⟨D, empty_supported, apart D⟩
    libConf := ⟨D, empty_supported, fun _ _ => rfl, apart D⟩
    noOwn := Finset.disjoint_empty_right _, parkHeap := rfl
    cpLk := fun _ _ _ e => (nomatch e), cpFree := fun _ _ _ e => (nomatch e)
    deadLk := fun _ h => (Finset.notMem_empty _ h).elim
    cpTh := fun _ h => (Finset.notMem_empty _ h).elim
    deadTh := fun _ h => (Finset.notMem_empty _ h).elim
    deadThr := fun _ h => (Finset.notMem_empty _ h).elim
    privApart := Finset.disjoint_empty_left _, libPrivApart := Finset.disjoint_empty_left _
    pcFree := Finset.disjoint_empty_left _, pcD := Finset.empty_subset _
    pcApart := Finset.disjoint_empty_left _, tokOut := fun _ _ _ _ => Finset.disjoint_empty_right _
    tsLkOut := fun _ _ _ _ e => (nomatch e), tsThOut := fun _ _ _ _ e => (nomatch e)
    tsOld := fun _ _ _ _ => Finset.disjoint_empty_right _, tsEnv := apart _
    privThr := Finset.disjoint_empty_left _, parkRest := ⟨emp, join_emp _⟩
    parkLk := fun _ h => (Finset.notMem_empty _ h).elim
    parkPriv := Finset.disjoint_empty_right _, bdWait := fun _ e => (nomatch e)
    tsLkOld := fun _ _ _ _ => Finset.disjoint_empty_right _
    tsThOld := fun _ _ _ _ => Finset.disjoint_empty_right _
    shWait := Finset.disjoint_empty_right _
    cpRun := fun _ h => (Finset.notMem_empty _ h).elim
    deadRun := fun _ h => (Finset.notMem_empty _ h).elim
    tkFree := Finset.disjoint_empty_right _, gFree := Finset.disjoint_empty_right _
    restThr := Finset.disjoint_empty_left _, libTok := Finset.disjoint_empty_left _
    libPrivThr := Finset.disjoint_empty_left _
    libOld := ⟨Finset.union_subset (Finset.empty_subset _) (Finset.empty_subset _),
      Finset.disjoint_empty_right _⟩ }
  change BigJoin (empty.part ((liberal k).part base)) empty.slots emp
  rw [base_part]
  exact empty_fits.prod

theorem marked : (sys M sem (guarded 1)).move (source empty) true (source empty) := by
  have per : (guarded 1).move (.inl rest) ∅ D .quiet true (.inl rest) := by
    change (V292a0645.SC.Pool.Env.rest M sem (liberal 1) D (fun x => x.free)
      resume (fun _ => False)).move rest ∅ D .quiet true rest
    exact V292a0645.SC.Pool.Comparison.rest_iff.mpr
      ⟨permission 1 (Finset.card_singleton _), subset_rfl, fun _ _ e => (nomatch e)⟩
  have m : (sys M sem (guarded 1)).move (source empty) true
      (D ∪ D ∪ supp (emp : Heap ℕ), empty, .inl rest) :=
    EMove.mk (fits 1) per (.quiet rfl) ⟨_, fits 1⟩ (Finset.disjoint_empty_left _)
  rw [Finset.union_self, NomSepAlg.supp_emp, Finset.union_empty] at m
  exact m

-- There are no pending bindings and no past bindings.
private theorem list_empty {bs : List (ℕ × ℕ)} (pred : PrAt bs rest) : bs = [] := by
  obtain ⟨pre, rfl, hp⟩ := pred
  cases pre with
  | nil => rfl
  | cons b _ => exact (Finset.notMem_empty _ (hp.wait b (List.mem_cons_self ..))).elim

theorem related (k : ℕ) :
    LzBackT M sem (observer k) id [] ⟨∅⟩ D empty ((guarded k).part (.inl rest)) rest
      D empty base := by
  have pr : V292a0645.SC.Pool.Proph [] rest := by
    constructor <;> simp [rest, V2a3fbcd1.SC.Pool.LzSt.start]
  refine ⟨[], rfl, pr, ?_, ?_, ?_, ?_, Finset.subset_union_left, ?_⟩
  · rw [show bdPerm ([] : List (ℕ × ℕ)) = 1 from rfl]
    have fixed : (1 : FinPerm ℕ) • rest.pool = empty := one_smul _ _
    refine ⟨by rw [fixed], by rw [fixed], by rw [fixed], emp, emp, join_emp _, ?_, ?_⟩
    · rw [show rest.pool.th.dom = ∅ from rfl, Finset.filter_empty]
      exact .empty
    · rw [one_smul]; exact join_emp _
  · rw [show bdPerm ([] : List (ℕ × ℕ)) = 1 from rfl]
    constructor <;> intro a <;> rw [one_smul]
    · change none = if a ∈ (∅ : Finset ℕ) ∨ a ∈ (∅ : Finset ℕ) then none else none
      simp
    · rw [show rest.pool.th.dom = ∅ from rfl, ite_eq_right (Finset.notMem_empty _)]
      exact (ite_self _).symm
  · refine ⟨fun _ => rfl, fun _ => rfl, rfl, join_emp _, fun _ => (ite_self _).symm,
      fun _ => (ite_self _).symm, empty_fits.prod, rfl, ?_, ?_⟩
    · exact ⟨subset_rfl, Finset.subset_union_left, Finset.sdiff_subset⟩
    · exact (Finset.union_empty _).symm
  · intro h _ _
    refine ⟨h, ?_⟩
    rw [show bdPerm ([] : List (ℕ × ℕ)) = 1 from rfl, one_smul]
    exact join_emp _
  · change Fits sem empty ((liberal k).part base)
    rw [base_part]
    exact ⟨_, empty_fits⟩

theorem transfer :
    (sys M sem (guarded 1)).Inf (source empty) ∧ PrAt [] rest ∧
    LzBackT M sem (observer 1) id [] ⟨∅⟩ D empty ((guarded 1).part (.inl rest)) rest
      D empty base ∧ (sys M sem (liberal 1)).Inf target := by
  have hi : (sys M sem (guarded 1)).Inf (source empty) := by
    refine ⟨(· = source empty), rfl, ?_⟩
    rintro _ rfl
    exact ⟨_, _, .refl _, marked, rfl⟩
  obtain ⟨bs, pred, run⟩ := V292a0645.SC.Pool.back_inf (hypotheses 1) hi
    (fun _ h => (reachable 1 h).1) (fun _ h => (reachable 1 h).2) (known 1) (invariant 1)
  have nil := list_empty pred
  subst bs
  exact ⟨hi, pred, related 1, run D empty base (related 1)⟩

end SSA.StandardLazyBack.Proofs.Quiet
