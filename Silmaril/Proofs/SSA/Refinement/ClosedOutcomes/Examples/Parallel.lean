module

public import Silmaril.SSA.Refinement.ClosedOutcomes.Examples.Defs
public import Silmaril.SSA.Refinement.ClosedOutcomes.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqLaws.Thms
import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolTrich.Thms
import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFork.Thms
import Silmaril.Proofs.SSA.Refinement.ClosedOutcomes.Examples.Choice

/-!
**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §§4.4, 4.6,
revision `865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`.
Silmaril countermodels for the role of I0. See `NOTICES/KrishnaswamiSSA`.
-/

public section
noncomputable section

namespace SSA.Refinement.ClosedOutcomes.Examples

open Nom SepAlg Pool
open scoped ProdAlg Pointwise
open Observations.Examples (World sem)

attribute [local instance] tokens parts

namespace Proofs

variable {w : World} {B D N : Finset ℕ} {p : Part ℕ World PUnit}
  {Sp : Finset ℕ → Set (Part ℕ World PUnit)}

private theorem choose_nonempty (w : World) : machine.step choose w ≠ some ∅ := by
  intro he
  obtain ⟨O, ho, mem, _⟩ := (choose_iff (w := w) (b := .inl .unit)).mpr ⟨rfl, rfl⟩
  rw [he] at ho
  cases Option.some.inj ho
  exact mem

theorem localAct (a : sig.Act) : machine.LocalAct a := by
  obtain ⟨k, ⟨⟩⟩ := a
  cases k
  · refine ⟨fun _ _ => Option.some_ne_none _, ?_, ?_⟩
    · exact fun _ _ he ho hb _ hd => (wait_no ⟨_, he, ho, hb, hd⟩).elim
    · exact fun _ _ he ho hb _ hd _ _ _ => (wait_no ⟨_, he, ho, hb, hd⟩).elim
  · refine ⟨fun _ _ => Option.some_ne_none _, ?_, ?_⟩
    · intro h g w O B b w' _ hj he ho hb _ hd
      obtain ⟨_, rfl⟩ := choose_iff.mp ⟨O, he, ho, hb, hd⟩
      exact ⟨h, hj⟩
    · intro h g w O B b w' h' g₂ w₂ _ hj he ho hb _ hd hj' hj₂ _
      obtain ⟨rfl, rfl⟩ := choose_iff.mp ⟨O, he, ho, hb, hd⟩
      obtain rfl := join_cancel hj hj'
      exact ⟨w₂, _, hj₂, rfl, b, rfl⟩

variable {d : Program}

private theorem safe_tick : SafeRetRev machine sem D tick p := by
  apply Machine.safeD_baseRev (Tree.supports_node_const (fun _ _ => rfl) (fun π _ => Tree.smul_bot π))
  intro g w hj
  refine ⟨Option.some_ne_none _, fun _ _ _ act _ => ?_⟩
  obtain ⟨_, rfl⟩ := choose_iff.mp act
  exact ⟨_, hj, Machine.safeD_botRev ..⟩

theorem safe_parallel (hc : d = blocked.thrF ∨ d = ⊥) : SafeRetRev machine sem D (parallel d) emp := by
  have hs : Supports (↑D : Set ℕ) (parallel d) := by
    intro π hπ
    rw [parallel]
    erw [Tree.smul_node]
    congr 1
    funext a
    cases a with
    | inl _ => exact (safe_tick (D := D) (p := emp)).supports π hπ
    | inr _ =>
      rcases hc with rfl | rfl
      · exact (Tree.thrF_supports sup_blocked) π hπ
      · exact Tree.smul_bot π
  have pr : Precise sem PUnit.unit := fun _ _ _ h h' _ _ =>
    (Set.mem_singleton_iff.mp h).trans (Set.mem_singleton_iff.mp h').symm
  apply Machine.safeD_forkRev hs pr (Set.mem_singleton _) (join_emp _)
  intro a _
  refine ⟨?_, fun _ _ => safe_tick⟩
  rcases hc with rfl | rfl
  · exact safe_blocked
  · exact Machine.safeD_botRev ..

variable {σ σ' : Config} {g : Part ℕ World PUnit} {t : ℕ}

private theorem child_no (hc : d = blocked.thrF ∨ d = ⊥)
    (hs : Step machine sem σ g t B N σ') (ht : σ.pool.val t = some (d, p)) : False := by
  rcases hc with rfl | rfl
  · rw [blocked, Tree.thrF_node] at ht
    obtain ⟨_, _, _, _, _, _, _, act, _⟩ := hs.base_inv ht
    exact wait_no act
  · exact hs.not_bot ht

private def Stage (d : Program) (m : FMap ℕ (Program × Part ℕ World PUnit)) : Prop :=
  ∃ t c p, m.val t = some (c, p) ∧ (c = parallel d ∨ c = tick ∨ c = ⊥) ∧
    ∀ i x r, i ≠ t → m.val i = some (x, r) → x = d

private theorem stage_step (hc : d = blocked.thrF ∨ d = ⊥) (hs : Step machine sem σ g t B N σ')
    (st : Stage d σ.pool) : Stage d σ'.pool := by
  obtain ⟨i, c, p, hi, code, other⟩ := st
  have eq : t = i := by
    by_contra ne
    obtain ⟨⟨x, r⟩, ent⟩ := FMap.mem_dom_iff.mp hs.mem_pool
    rw [other _ _ _ ne ent] at ent
    exact child_no hc hs ent
  subst i
  rcases code with rfl | rfl | rfl
  · obtain ⟨pc, pp, pp', z, a, T, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hs.fork_inv hi
    refine ⟨t, tick, pp', FMap.val_insert_self .., .inr (.inl rfl), ?_⟩
    intro i x r ne h
    change ((σ.pool.insert a (d, pc)).insert t (tick, pp')).val i = _ at h
    rw [FMap.val_insert_of_ne _ ne] at h
    by_cases eq : i = a
    · rw [eq, FMap.val_insert_self] at h
      exact (Prod.mk.inj (Option.some.inj h)).1.symm
    · rw [FMap.val_insert_of_ne _ eq] at h
      exact other _ _ _ ne h
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := hs.base_inv hi
    refine ⟨t, ⊥, _, FMap.val_insert_self .., .inr (.inr rfl), fun i x r ne h => ?_⟩
    exact other _ _ _ ne ((FMap.val_insert_of_ne _ ne _).symm.trans h)
  · exact (hs.not_bot hi).elim

variable {E' : Pool.Env ℕ World PUnit (Val ℕ)} {T : Tbl ℕ World PUnit} {o : Option PUnit}
  {u v : E'.Q}

private theorem stage_reach (hc : d = blocked.thrF ∨ d = ⊥) {y : Finset ℕ × Config × E'.Q}
    (hr : (sys machine sem E').Reach (D, Cfg.one T t (parallel d) p o, u) y) :
    Stage d y.2.1.pool := by
  induction hr with
  | refl =>
    refine ⟨t, parallel d, _, FMap.val_single_self .., .inl rfl, fun i _ _ ne ent => ?_⟩
    exact (ne (Finset.mem_singleton.mp (FMap.mem_dom_of_eq_some ent))).elim
  | tail _ hs ih =>
    rcases hs with hs | ⟨_, hm⟩
    · cases hs with | mk _ st _ => exact stage_step hc st ih
    · cases hm with
      | mk _ _ mv _ _ =>
        dsimp only
        rw [mv.pool_eq]
        exact ih

private theorem awake {c : Program} (h : c = parallel d ∨ c = tick ∨ c = ⊥) :
    ¬ LocalOutcomes.Waits machine σ w c := by
  rcases h with rfl | rfl | rfl
  · exact fun hw => LocalOutcomes.waits_node.mp hw
  · exact fun hw => choose_nonempty w (LocalOutcomes.waits_node.mp hw)
  · rintro ⟨_, _, eq, _⟩
    exact Tree.bot_ne_node _ _ eq

theorem parallel_not_stuck (hc : d = blocked.thrF ∨ d = ⊥) [MulAction (FinPerm ℕ) E'.Q]
    (he : Start E' D T t (emp : Part ℕ World PUnit) o u) (ho : StopOk sem (fun _ => ∅) o)
    (hf : Fits sem (Cfg.one T t (parallel d) emp o) (E'.part u)) :
    ¬ StuckAt machine sem E' D (Cfg.one T t (parallel d) emp o) u v := by
  have hv := Machine.SafeDRev.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
    (safe_parallel (D := D) hc)
  have nf K ρ (hr : (sys machine sem E').Reach (D, Cfg.one T t (parallel d) emp o, u) (K, ρ, v)) :=
    (hv.runs E' D u t T o subset_rfl he ho hf K ρ v hr).nofault
  intro hs
  obtain ⟨K, ρ, z, hr, _, _, hw, _⟩ := (LocalOutcomes.stuckAt_iff hf nf).mp hs
  obtain ⟨i, c, p, ent, ready, _⟩ := stage_reach hc hr
  exact awake ready (hw i c p ent)

theorem siblings :
    ∃ K σ z, GStep machine sem emp {0} (initial (parallel blocked.thrF)) {1} K σ ∧
      FitsAt sem σ emp z ∧ DeadlockOutcomes.EmptyAction machine σ z.1 ∧
      ∃ p r, σ.pool.val 0 = some (tick, p) ∧ σ.pool.val 1 = some (blocked.thrF, r) ∧
        GStep machine sem emp K σ ∅ K (σ.setThr 0 ⊥ p) := by
  have hd := Finset.mem_singleton_self 0
  have hr := related hd (safe_parallel (.inl rfl))
  let c := parallel blocked.thrF
  have ht : (initial c).pool.val 0 = some (c, emp) := FMap.val_single_self ..
  obtain ⟨pc, pp, hs⟩ := Pool.step_fork (a := 1) (fit c) ht (hr.noFault ht)
    (by simp [initial, Cfg.closed]) (by simp [initial, Cfg.closed]) rfl (by change 1 ∉ (∅ : Finset ℕ); simp)
  have step := GStep.mk (D := {0}) (fit c) hs (by simp [Machine.DetCounter.supp_tok])
  let σ := ((((initial c).setThr 1 blocked.thrF pc).withTbl
    (Tbl.nil.thIns 1 (PUnit.unit, .running))).setThr 0 tick pp).setTok 1 PUnit.unit
  have root : σ.pool.val 0 = some (tick, pp) := FMap.val_insert_self ..
  have child : σ.pool.val 1 = some (blocked.thrF, pc) :=
    (FMap.val_insert_of_ne _ (by decide : 1 ≠ 0) _).trans (FMap.val_insert_self ..)
  obtain ⟨z, hf⟩ := hs.fits ⟨_, fit c⟩
  refine ⟨_, σ, z, step, hf, ?_, pp, pc, root, child, pick hf root (.inr .unit)⟩
  rw [blocked, Tree.thrF_node] at child
  exact ⟨1, _, _, false, .unit, _, child, Tree.forget_node .., rfl⟩

theorem scheduler_only :
    .deadlock ∈ observed machine (parallel blocked.thrF) .absent ∧
      ¬ StuckAt machine sem idle {0} (initial (parallel blocked.thrF)) .unit .unit := by
  have hd := Finset.mem_singleton_self 0
  have hr := related hd (safe_parallel (.inl rfl))
  obtain ⟨K, σ, z, step, hf, empty, _⟩ := siblings
  exact ⟨(Related.blocked_iff equivariant hr).mpr (.inr ⟨_, K, σ, z, .single step, hf, empty⟩),
    parallel_not_stuck (.inl rfl) (start hd) (stopOk_empty none) ⟨_, fit _⟩⟩

theorem upper_not_blocked : .deadlock ∉ observed machine (parallel ⊥) .absent := by
  have hd := Finset.mem_singleton_self 0
  have hr := related hd (safe_parallel (.inr rfl))
  intro h
  rcases (Related.blocked_iff equivariant hr).mp h with dead | ⟨B, K, σ, z, path, hf, he⟩
  · exact parallel_not_stuck (.inr rfl) (start hd) (stopOk_empty none) ⟨_, fit _⟩ dead
  rw [Cfg.closed_eq_one] at path
  obtain ⟨i, c, p, ent, ready, other⟩ := stage_reach (.inr rfl)
    (reach_still_iff (u := .unit) (u' := .unit) |>.mpr ⟨B, path⟩)
  obtain ⟨t, x, r, a, b, κ, ht, heq, empty⟩ := he
  have code : x = parallel ⊥ ∨ x = tick ∨ x = ⊥ := by
    by_cases h : t = i
    · subst t
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ent))
      exact ready
    · exact .inr (.inr (other _ _ _ h ht))
  apply awake (w := z.1) (σ := σ) code
  obtain ⟨v, κ', rfl, hv, _⟩ := Tree.forget_eq_node heq
  exact ⟨_, _, rfl, empty⟩

/-- Before any step, a singleton blocked child can match observer moves beside bottom. -/
private inductive ChildSim (E : Pool.Env ℕ World PUnit (Val ℕ)) :
    Finset ℕ × Config × E.Q → Finset ℕ × Config × E.Q → Prop
  | mk {D : Finset ℕ} {T : Tbl ℕ World PUnit} {t : ℕ} {p : Part ℕ World PUnit} {o : Option PUnit} {q : E.Q} :
      ChildSim E (D, Cfg.one T t blocked.thrF p o, q) (D, Cfg.one T t ⊥ p o, q)

private theorem simulate : (sys machine sem E').Sim (sys machine sem E') (ChildSim E') := by
  constructor
  · rintro _ _ _ ⟨⟩ hs
    cases hs with
    | mk _ st _ =>
      obtain rfl := Finset.mem_singleton.mp st.mem_pool
      exact (child_no (.inl rfl) st (FMap.val_single_self ..)).elim
  · rintro _ _ b _ ⟨⟩ hm
    cases hm with
    | mk hf mv action fit fresh =>
      cases action with
      | quiet h =>
        exact ⟨b, _, .mk (fitsAt_one_iff.mp hf) mv (.quiet h) (fits_one_iff.mp fit) fresh, id, .mk⟩
      | node act dis =>
        exact ⟨b, _, .mk (fitsAt_one_iff.mp hf) mv (.node act dis) (fits_one_iff.mp fit) fresh, id, .mk⟩
      | cont h _ _ => cases h
  · rintro _ _ ⟨⟩ _
    exact ⟨_, _, FMap.val_single_self ..⟩

private theorem child_le : LeSRev machine sem Sp D blocked.thrF ⊥ p := by
  refine ⟨safe_blocked, Machine.safeD_botRev .., showsLeS_iff.mpr ?_⟩
  intro E _ K q t T o _ _ _ _
  obtain ⟨e, a, v, i⟩ := PoolLe.of_until ((simulate (E' := E)).until (fun _ _ => False))
    (by rintro _ _ ⟨⟩; exact ⟨rfl, fun h => (Finset.singleton_ne_empty _ h).elim⟩)
    (fun _ _ h => h.elim) (ChildSim.mk (D := K) (T := T) (t := t) (p := p) (o := o) (q := q))
  exact ⟨e, a, v, i⟩

theorem parallel_order (D : Finset ℕ) :
    Observations.Order machine sem {Observations.dead} (fun _ => ∅) D
      (parallel blocked.thrF) (parallel ⊥) emp := by
  have base : LeRev machine sem D (parallel blocked.thrF) (parallel ⊥) emp :=
    LeSRev.fork Machine.DetCounter.tok_w1 (fun a => (localAct a).persAct)
      equivariant noInvent Observations.Examples.sem_equivariant (safe_parallel (.inl rfl))
      (safe_parallel (.inr rfl)) (fun _ _ _ _ _ _ => child_le)
      (fun _ _ _ _ _ _ _ _ => LeSRev.refl safe_tick)
  refine ⟨base, ?_⟩
  rintro E _ K q t T o hd he ho hf P mem q' stuck
  obtain rfl := Set.mem_singleton_iff.mp mem
  exact (parallel_not_stuck (.inl rfl) he ho hf (OpenLock.Correspondence.stuckAt_iff.mp stuck)).elim

theorem not_subset :
    ¬ observed machine (parallel blocked.thrF) .absent ⊆ observed machine (parallel ⊥) .absent :=
  fun h => upper_not_blocked (h scheduler_only.1)

theorem both_diverge :
    .diverge ∈ observed machine (parallel blocked.thrF) .absent ∧
      .diverge ∈ observed machine (parallel ⊥) .absent := by
  obtain ⟨K, σ, _, fork, _, _, p, _, _, _, parent⟩ := siblings
  have path := RunG.step fork (.single parent)
  have div : DivAt machine sem idle {0} (initial (parallel blocked.thrF)) .unit .unit :=
    ⟨K, σ.setThr 0 ⊥ p, reach_still_iff.mpr ⟨_, path⟩,
      Sys.Div.of_bot ⟨0, p, FMap.val_insert_self ..⟩⟩
  have ht := Finset.mem_singleton_self 0
  have h := (Related.divergence equivariant (related ht (safe_parallel (.inl rfl)))).mpr div
  have he : supp (𝔸 := ℕ) (emp : Part ℕ World PUnit) ⊆ {0} := by simp [supp_emp]
  exact ⟨h, LeSRev.diverges_closed equivariant (parallel_order {0}).base
    (fit (parallel blocked.thrF)) ht he he h⟩

end Proofs
end SSA.Refinement.ClosedOutcomes.Examples
