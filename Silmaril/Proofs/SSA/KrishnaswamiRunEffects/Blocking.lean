module

public import Silmaril.SSA.KrishnaswamiRunEffects.Blocking.Defs

/-! Silmaril proof of Neel Krishnaswami's blocked-branch example
in *ssa-v2*, invariant-safety §7.10 (L10). -/

public noncomputable section
namespace SSA.RunEffects.Blocking.Proofs

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

private theorem result_eq {a : sig.Act} {w w' : Heap ℕ} {B : Finset ℕ} {b : Reply}
    (h : machine.ActStep a w B b w') : a.kind = true ∧ B = ∅ ∧ w' = w := by
  obtain ⟨O, eq, mem, sub, _⟩ := h
  obtain ⟨_ | _, ⟨⟩⟩ := a
  · cases Option.some.inj eq
    exact False.elim mem
  · cases Option.some.inj eq
    obtain ⟨z, eq⟩ := mem
    obtain ⟨pair, dj⟩ := Res.eq_of_mk_eq_mk_empty eq.symm
    have hempty : B = ∅ := Finset.subset_empty.mp fun _ hx => (Finset.disjoint_left.mp dj hx (sub hx)).elim
    exact ⟨rfl, hempty, congrArg Prod.snd pair⟩

private theorem coin_step (w : Heap ℕ) (b : Reply) : machine.ActStep coin w ∅ b w :=
  ⟨_, rfl, ⟨b, rfl⟩, Finset.empty_subset _, Finset.disjoint_empty_left _⟩

private theorem supports_branch (s : Set ℕ) (b : Reply) : Supports s (branch b) := by
  intro π _
  cases b with
  | inl _ => exact Tree.smul_ret ..
  | inr _ =>
    unfold branch wait
    rw [Tree.smul_node_mk]
    simp only [Tree.smul_ret]

theorem supports_program (s : Set ℕ) : Supports s program := by
  intro π h
  unfold program coin
  rw [Tree.smul_node_mk]
  congr 1
  funext b
  have hb : π⁻¹ • b = b := by cases b <;> rfl
  rw [hb]
  exact supports_branch s b π h

private theorem choose_step (w : Heap ℕ) (b : Reply) : machine.Step program w ∅ (branch b) w :=
  machine.step_node_iff.mpr
    ⟨b, coin_step w b, ⟨∅, supports_program _, Finset.disjoint_empty_left _⟩, rfl⟩

theorem oneOut (w : Heap ℕ) : machine.OneOut program w := by
  refine ⟨?_, .inr ⟨Res.mk ∅ (PUnit.unit, w), ?_, ?_, ?_⟩⟩
  · rintro ⟨_, _, _, _, _, _, bad⟩
    exact Option.some_ne_none _ bad
  · exact ⟨∅ ∪ ∅, .unit, w, .step (choose_step w (.inl .unit)) (.ret _ _), by simp⟩
  · intro h
    obtain ⟨_, b, _, _, _, div⟩ := machine.diverges_node_iff.mp h
    cases b with
    | inl _ => exact machine.not_diverges_ret div
    | inr _ => exact machine.not_diverges_node_ret div
  · rintro o ⟨_, _, _, ex, rfl⟩
    obtain ⟨_, b, _, _, step, _, ex, rfl⟩ := machine.exits_node_iff.mp ex
    obtain ⟨_, rfl, rfl⟩ := result_eq step
    cases b with
    | inl _ =>
      obtain ⟨rfl, rfl, rfl⟩ := machine.exits_ret_iff.mp ex
      simp
    | inr _ =>
      obtain ⟨_, _, _, _, st, _⟩ := machine.exits_node_iff.mp ex
      exact Bool.noConfusion (result_eq st).1

theorem blocked (w : Heap ℕ) : machine.Blocked program w :=
  ⟨_, w, wait, _, .step (choose_step w (.inr .unit)) (.refl _ _), rfl, rfl⟩

private theorem safe_branch (b : Reply) (D : Finset ℕ) (p : Part ℕ (Heap ℕ) PUnit) :
    machine.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.thrF (branch b)) p := by
  have sup := Tree.thrF_supports (Fml := PUnit) (supports_branch (↑D) b)
  cases b with
  | inl _ =>
    rw [branch, Tree.thrF_ret] at sup ⊢
    exact Machine.safeD_retRev sup (Set.mem_univ _)
  | inr _ =>
    unfold branch wait at sup ⊢
    rw [Tree.thrF_node_mk] at sup ⊢
    refine Machine.safeD_baseRev sup fun _ _ _ => ⟨Option.some_ne_none _, ?_⟩
    exact fun _ _ _ h _ => Bool.noConfusion (result_eq h).1

theorem valid (D : Finset ℕ) (p : Part ℕ (Heap ℕ) PUnit) :
    ValidRuns machine sem (fun _ => Set.univ) (fun _ => ∅) D thread p := by
  apply Machine.SafeDRev.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
  have sup := Tree.thrF_supports (Fml := PUnit) (supports_program (↑D))
  unfold thread
  unfold program coin at sup ⊢
  rw [Tree.thrF_node_mk] at sup ⊢
  refine Machine.safeD_baseRev sup fun _ _ j => ⟨Option.some_ne_none _, ?_⟩
  intro B b w' h _
  obtain ⟨_, _, rfl⟩ := result_eq h
  exact ⟨p.1, j, safe_branch b _ _⟩

theorem det (D : Finset ℕ) (p : Part ℕ (Heap ℕ) PUnit) : Pool.DetR machine sem D thread p :=
  ⟨∅, program, supports_program _, fun _ _ _ w _ => oneOut w, LeR.refl (valid _ p)⟩

local instance : SepAlg (Part ℕ (Heap ℕ) PUnit) :=
  (inferInstance : NomSepAlg ℕ (Part ℕ (Heap ℕ) PUnit)).toSepAlg

private abbrev stalled : Tree (thrSigF ℕ PUnit sig).R PUnit :=
  Tree.thrF (branch (.inr .unit))

private theorem stalled_dead (K : Finset ℕ) :
    (sys machine sem (Pool.Env.still PUnit emp)).Dead
      (K, Cfg.one Tbl.nil 0 stalled emp none, PUnit.unit) := by
  unfold stalled branch wait
  rw [Tree.thrF_node_mk]
  constructor
  · rintro ⟨s, p', hs⟩
    have eq : s = 0 := one_thr_eq (FMap.mem_dom_of_eq_some hs)
    subst s
    rw [show (Cfg.one _ _ _ _ _).pool.val _ = _ from FMap.val_single_self _ _] at hs
    exact Tree.bot_ne_node _ _ (Prod.mk.inj (Option.some.inj hs)).1.symm
  · rintro v (hs | ⟨_, mv⟩)
    · cases hs with
      | @mk _ _ _ _ s _ _ _ _ step _ =>
        have eq : s = 0 := one_thr_eq step.mem_pool
        subst s
        obtain ⟨_, _, _, _, _, _, _, bad, _⟩ := step.base_inv (FMap.val_single_self _ _)
        exact Bool.noConfusion (result_eq bad).1
    · cases mv with
      | mk _ bad _ _ _ => exact bad

theorem not_nb (D : Finset ℕ) : ¬ Pool.NbR machine sem (fun _ => ∅) D thread emp := by
  intro h
  let K := insert 0 D
  let E := Pool.Env.still PUnit (emp : Part ℕ (Heap ℕ) PUnit)
  let σ := Cfg.one Tbl.nil 0 thread (emp : Part ℕ (Heap ℕ) PUnit) none
  have fit : FitsAt sem σ emp emp := fitsAt_one (join_emp _)
  have sup : supp (𝔸 := ℕ) (emp : Part ℕ (Heap ℕ) PUnit) ⊆ K := by
    rw [supp_emp]
    exact Finset.empty_subset _
  have init : Start E K Tbl.nil 0 emp none PUnit.unit :=
    start_still sup (Finset.mem_insert_self ..) sup
  apply nbR_iff.mp h E K .unit 0 Tbl.nil none (Finset.subset_insert _ _) init
    (stopOk_empty none) ⟨_, fit⟩ .unit
  have ht : σ.pool.val 0 = some (thread, emp) := FMap.val_single_self ..
  obtain ⟨_, big, j⟩ := Cfg.take_thr fit.prod ht
  unfold thread program coin at ht
  rw [Tree.thrF_node_mk] at ht
  have step := Step.base (sem := sem) ht big j (coin_step _ (.inr .unit)) j.1
  change Step machine sem σ emp 0 ∅ _ (σ.setThr 0 stalled emp) at step
  rw [show σ.setThr 0 stalled emp = Cfg.one Tbl.nil 0 stalled emp none from
    Cfg.one_setThr' ..] at step
  have s := EStep.mk (D := K) (part := E.part) (q := PUnit.unit)
    fit step (Finset.disjoint_empty_left _)
  exact ⟨_, _, Relation.ReflTransGen.single (.inl s), Finset.singleton_ne_empty 0, stalled_dead _⟩

private theorem reply_fixed (π : FinPerm ℕ) (b : Reply) : π • b = b := by
  cases b <;> rfl

theorem equivariant : machine.Equivariant := by
  rintro π ⟨_ | _, ⟨⟩⟩ w
  · change some ∅ = some ((π • ·) '' (∅ : Set (Res ℕ (Reply × Heap ℕ))))
    rw [Set.image_empty]
  · have eq (b : Reply) : π • Res.mk (∅ : Finset ℕ) (b, w) = Res.mk ∅ (b, π • w) := by
      rw [Res.smul_mk, Finset.map_empty]
      change Res.mk ∅ (π • b, π • w) = _
      rw [reply_fixed]
    change some (Set.range (fun b : Reply => Res.mk ∅ (b, π • w))) =
      some ((π • ·) '' Set.range (fun b : Reply => Res.mk ∅ (b, w)))
    congr 1
    ext x
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨_, ⟨b, rfl⟩, eq b⟩
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
      exact ⟨b, (eq b).symm⟩

theorem noInvent : machine.NoInvent := by
  rintro ⟨_ | _, ⟨⟩⟩ w O hs o mem
  · cases Option.some.inj hs
    exact False.elim mem
  · cases Option.some.inj hs
    obtain ⟨b, rfl⟩ := mem
    rw [Res.supp_mk, Finset.sdiff_empty]
    exact (supp_subset (supports_pair (fun π _ => reply_fixed π b)
      (supports_iff_supp.mpr (Finset.Subset.refl _)))).trans Finset.subset_union_right

theorem localAct (a : sig.Act) : machine.LocalAct a := by
  constructor
  · exact fun _ _ => Option.some_ne_none _
  · intro h g w O B b w' _ hj eq mem sub _ dis
    obtain ⟨_, _, rfl⟩ := result_eq (a := a) ⟨O, eq, mem, sub, dis⟩
    exact ⟨h, hj⟩
  · intro h g w O B b w' h' g₂ w₂ _ hj eq mem sub _ dis hj' hj₂ _
    obtain ⟨kind, rfl, rfl⟩ := result_eq (a := a) ⟨O, eq, mem, sub, dis⟩
    obtain rfl := join_cancel hj' hj
    have : a = coin := by obtain ⟨k, ⟨⟩⟩ := a; cases kind; rfl
    subst a
    exact ⟨w₂, _, hj₂, rfl, ⟨b, rfl⟩⟩

end SSA.RunEffects.Blocking.Proofs
