module

public import Silmaril.SSA.RunCong.Closed.TokenNames.Defs
public import Silmaril.SSA.RunCong.Closed.Adequacy.Thms
public import Silmaril.SSA.Refinement.ExternalCuts.Transfer.Thms

public section

namespace SSA.RunCong.Closed.TokenNames.Proofs

open Nom SepAlg Pool
open scoped ProdAlg Pointwise

attribute [local instance] resourceAlg

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 ℕ)

theorem precise (R : Formula) : Precise sem R := by
  rintro z p q hp hq sp sq
  rcases R with ⟨(_ | i), (_ | a)⟩
  any_goals exact (Set.mem_singleton_iff.mp hp).trans (Set.mem_singleton_iff.mp hq).symm
  obtain ⟨b, _, rfl⟩ := hp
  obtain ⟨b', _, rfl⟩ := hq
  have h := (runTok_sub sp).symm.trans (runTok_sub sq)
  exact congrArg (runTok (Heap ℕ) i) (congrArg Excl.val (Option.some.inj h))

theorem equivariant (π : FinPerm ℕ) (R : Formula) (p : Resource) (h : p ∈ sem R) :
    π • p ∈ sem (π • R) := by
  rcases R with ⟨(_ | i), (_ | a)⟩
  any_goals
    obtain rfl := Set.mem_singleton_iff.mp h
    rfl
  obtain ⟨b, hb, rfl⟩ := h
  exact ⟨π.toPerm b, π.toPerm.injective.ne hb, smul_runTok π i _⟩

private theorem token_supp : supp (𝔸 := ℕ) (token 1 2) = {1, 2} := by
  simp [token, supp_runTok, supp_prod, Val.supp_name]

private noncomputable abbrev next (a : ℕ) : Code :=
  newlockN (.name 1, .name a) fun _ => Tree.ret .unit

private theorem next_smul (π : FinPerm ℕ) (h : π.toPerm 1 = 1) (a : ℕ) :
    π • next a = next (π.toPerm a) := by
  refine (Tree.smul_node_mk (S := thrSigF ℕ Formula (Std.modelD16 ℕ).sig) π (.inr .newlock)
    _ fun _ => Tree.ret PUnit.unit).trans ?_
  exact node_congr (congrArg (fun i => (Val.name i, Val.name (π.toPerm a))) h)
    fun _ => Tree.smul_ret _ _

private theorem named : Supports (↑names : Set ℕ) program := by
  intro π hp
  refine (Tree.smul_node_mk (S := thrSigF ℕ Formula (Std.modelD16 ℕ).sig) π (.inr .newlock)
    _ next).trans ?_
  refine node_congr rfl fun a => ?_
  have cancel : ∀ b : ℕ, π • (π⁻¹ • b) = b := smul_inv_smul π
  exact (next_smul π (hp 1 (by simp [names])) _).trans (congrArg next (cancel a))

private abbrev Ready (D : Finset ℕ) (c : Code) (p : Resource) :=
  SafeRetRev M sem D c p ∧ NbRel M sem (fun _ => Set.univ) (fun _ => ∅) D c p

private theorem alloc {D : Finset ℕ} {R : Formula} {k : ℕ → Code} {p q r : Resource}
    (hc : Supports (↑D : Set ℕ) (newlockN R k)) (hm : q ∈ sem R) (hj : Join q r p)
    (hk : ∀ a ∉ D, ∀ p', Join r (cell (Heap ℕ) a (LCell.full false R)) p' →
      Ready (insert a D) (k a) p') : Ready D (newlockN R k) p := by
  refine ⟨Machine.safeD_newlockRev hc (precise R) hm hj fun a ha p' h => (hk a ha p' h).1, ?_⟩
  exact Machine.piSafe_thrRev ((M).psiNb_ret _ _ _) rfl
    (Machine.safeDF_newlockRev hc (precise R) hm hj fun a ha p' h => (hk a ha p' h).2)

private theorem ready {D : Finset ℕ} (hD : names ⊆ D) (h₂ : 2 ∈ D) :
    Ready D program (token 1 2) := by
  have hc := named.mono (Finset.coe_subset.mpr hD)
  refine alloc (R := (.num 0, .num 0)) (k := next) hc rfl (join_comm (join_emp _)) ?_
  intro a ha p' hj
  have hn : Supports (↑(insert a D) : Set ℕ) (next a) := fun π hp =>
    (next_smul π (hp 1 (Finset.mem_insert_of_mem (hD (by simp [names])))) a).trans
      (congrArg next (hp a (Finset.mem_insert_self _ _)))
  refine alloc hn ⟨2, fun e => ha (e ▸ h₂), rfl⟩ hj ?_
  intro b _ r _
  have hend : Supports (↑(insert b (insert a D)) : Set ℕ) (Tree.ret .unit : Code) :=
    fun π _ => Tree.smul_ret π _
  exact ⟨Machine.safeD_retRev hend (Set.mem_univ _),
    Machine.piSafe_retRev hend ((M).psiNb_ret _ _ _) (Set.mem_univ _)⟩

theorem valid : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) names program (token 1 2) := by
  refine ⟨named, fun E _ D q t T o hD hs ho hf => ?_⟩
  have h₂ : 2 ∈ D := hs.part (by rw [token_supp]; simp)
  have hv := (ready hD h₂).1.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
  exact hv.runs E D q t T o subset_rfl hs ho hf

-- Adapt Krishnaswami's fitsAt_closed. An empty table admits detached
-- run tokens, so the product may have a nonempty run-token map.
theorem fits : FitsAt sem initial emp (token 1 2) := by
  have hs : initial.slots = insert Slot.rest (insert Slot.env {Slot.thr 0}) := by
    simp [initial, Cfg.slots, Cfg.closed]
  refine ⟨?_, ⟨fun _ => rfl, fun _ => rfl, fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩,
    ⟨fun _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩,
    Finset.disjoint_empty_right _⟩
  rw [hs]
  have h := BigJoin.singleton (initial.part emp) (Slot.thr 0)
  rw [Cfg.part_thr_of (e := (program, token 1 2)) (FMap.val_single_self _ _)] at h
  have h' := BigJoin.insert (i := Slot.env) (by simp) h (join_comm (join_emp _))
  exact BigJoin.insert (i := Slot.rest) (by simp) h' (join_comm (join_emp _))

theorem scheduler : ¬ (M).withSched.Faults (run (St.init program.forget)) emp ∧
    ¬ (M).withSched.Blocked (run (St.init program.forget)) emp := by
  let D := insert 2 names
  have sub : names ⊆ D := Finset.subset_insert _ _
  have hstart : Start (Pool.Env.still PUnit (emp : Resource)) D Tbl.nil 0 (token 1 2) none .unit :=
    start_still (by simp [supp_emp]) (by simp [D, names]) (by rw [token_supp]; decide)
  have h0 := Designated.SC.Std.mt_not_blocked (𝔸 := ℕ)
  obtain ⟨hs, hnb⟩ := ready sub (Finset.mem_insert_self _ _)
  have he : (M).Equivariant := Ref.ModelD16.mt_equivariant Std.equivariantD16
  refine ⟨(Refinement.SchedulerAdequacy.of_validRuns valid sub hstart fits).excludes_faults he, ?_⟩
  intro h
  have st := (blocked_closed_iff_stuckAt_runs he valid sub hstart fits h0).mp h
  exact ExternalCuts.neverStuck_of_piSafe h0 hs hnb (Pool.Env.still PUnit emp) D .unit 0 Tbl.nil none
    subset_rfl hstart (stopOk_empty _) ⟨_, fits⟩ _ (Set.mem_singleton _) .unit st

-- At the smaller reservation the first allocation may choose 2. The
-- exclusive token needed to enable the second allocation then cannot exist.
theorem stuck : StuckAt M sem (Pool.Env.still PUnit emp) names initial .unit .unit := by
  let R : Formula := (.num 0, .num 0)
  let cl := cell (Heap ℕ) 2 (LCell.full false R)
  obtain ⟨p, hj⟩ : ∃ p, Join (token 1 2) cl p :=
    ⟨_, join_comm (join_runTok_of_not_mem (z := cl) (.name 1, .name 2) (Finset.notMem_empty _))⟩
  let σ := (initial.withTbl (initial.toTbl.lkIns 2 (R, .free emp))).setThr 0 (next 2) p
  have step : Step M sem initial emp 0 {2} {2} σ :=
    Step.newlock (R := R) (κ := next) (FMap.val_single_self _ _)
      (TAct.newlock 2 R emp (precise R) rfl rfl (join_comm (join_emp _)) hj)
  have fresh : Disjoint {2} (names ∪ supp (token 1 2).1) := by
    change Disjoint {2} (names ∪ supp (𝔸 := ℕ) (emp : Heap ℕ))
    rw [supp_emp, Finset.union_empty]
    decide
  have run := RunG.single (GStep.mk fits step fresh)
  have dom : σ.pool.dom = {0} := by
    change insert 0 ({0} : Finset ℕ) = {0}
    simp
  have hmain : σ.pool.val 0 = some (next 2, p) := FMap.val_insert_self _ _ _
  refine ⟨_, σ, reach_still_iff.mpr ⟨_, run⟩, by simp [dom], ?_, ?_⟩
  · rintro ⟨i, r, h⟩
    obtain rfl : i = 0 := Finset.mem_singleton.mp (dom ▸ FMap.mem_dom_of_eq_some h)
    exact Tree.bot_ne_node _ _ (Prod.mk.inj (Option.some.inj (hmain.symm.trans h))).1.symm
  · rintro ⟨K, ρ, ⟨⟩⟩ (hs | ⟨_, hm⟩)
    · obtain ⟨_, hs⟩ := estep_still_iff.mp hs
      cases hs with
      | mk _ act _ =>
        have hi := act.mem_pool
        change _ ∈ σ.pool.dom at hi
        rw [dom, Finset.mem_singleton] at hi
        cases hi
        obtain ⟨_, _, _, _, _, _, alloc, _⟩ := act.newlock_inv hmain
        obtain ⟨_, _, _, ⟨b, hb, rfl⟩, hj', _, _⟩ := alloc.newlock_inv
        have a := runTok_sub (show Sub (token 1 2) p from ⟨_, join_comm hj⟩)
        have a' := runTok_sub (show Sub (token 1 b) p from ⟨_, join_comm hj'⟩)
        exact hb (Val.name.inj (congrArg (fun f => f.val.2) (Option.some.inj (a'.symm.trans a))))
    · cases hm with
      | mk _ h _ _ _ => exact h.elim

theorem reserved : 0 ∈ names ∧ (token 1 2).2.2.2.dom ⊆ names ∧
    supp (𝔸 := ℕ) (token 1 2).1 ⊆ names ∧ ¬ supp (𝔸 := ℕ) (token 1 2) ⊆ names := by
  change 0 ∈ names ∧ {1} ⊆ names ∧ supp (𝔸 := ℕ) (emp : Heap ℕ) ⊆ names ∧ _
  rw [supp_emp, token_supp]
  decide

theorem not_valid_here : ¬ Valid M sem (Pool.Env.still PUnit emp)
    (fun _ => Set.univ) (fun _ => ∅) 0 (names, initial, .unit) := by
  intro h
  have hr := RelRuns.init (c := program) (p := token 1 2) h fits reserved.2.1 reserved.1
  exact scheduler.2 (((RelRuns.iff_related.mp hr).blocked_iff
    (Ref.ModelD16.mt_equivariant Std.equivariantD16)).mpr (Or.inl stuck))

end SSA.RunCong.Closed.TokenNames.Proofs
