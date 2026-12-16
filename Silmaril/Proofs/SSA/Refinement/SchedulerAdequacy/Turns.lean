module

public import Silmaril.SSA.Refinement.SchedulerAdequacy.ReturningDefs
import Silmaril.SSA.Krishnaswami.Thread.PoolHoles.Thms
import Silmaril.SSA.DeadlockOutcomes.Thms

/-! Erasing a child's return in Neel Krishnaswami's SC scheduler.
The two turns use the support argument from Silmaril's ThreadCounterexamples.
See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.SchedulerAdequacy.ReturningChild

open Nom SepAlg Pool Outbox.N5
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

variable {M : Machine A (Std.modelD16 A).sig (Heap A)} {l t t₀ a : A}
  {g p z : Resources A} {r r' : A → Code A} {D B N : Finset A}

local notation "sem" => Std.Fml.sem
local notation "cfg" => Cfg A (Ref.ModelD16.sig (Std.modelD16 A)) (Heap A) (Std.Fml A) PUnit
local notation "frame" => Pool.Env A (Heap A) (Std.Fml A) PUnit
local notation "owned" => part l (Val.num 0)

variable {σ τ : Cfg A (Std.modelD16 A).sig (Heap A) (Std.Fml A) PUnit}
  {E : Pool.Env A (Heap A) (Std.Fml A) PUnit}

namespace Proofs

private theorem smul_join (π : FinPerm A) (b : A) (k : Code A) :
    π • joinN b k = joinN (π b) (π • k) := by
  rw [joinN, joinN, Tree.smul_node]
  rfl

private theorem supported (hl : l ∈ D) (hr : ∀ (π : FinPerm A) b, π • r b = r (π b)) :
    Supports (↑D : Set A) (spawn l r) := by
  refine supports_node_fun ?_ ?_ (Finset.Subset.refl D)
  · intro π hπ
    change (⟨.inr .fork, (NaturalOrder.N7.emptyF A, zero (π l))⟩ :
      (thrSigF A (Std.Fml A) (Std.modelD16 A).sig).Act) = _
    rw [hπ l hl]
  · intro π _ b
    cases b with
    | inl b =>
      change π • joinN b (r b) = joinN (π b) (r (π b))
      rw [smul_join, hr]
    | inr _ => exact Tree.smul_ret π PUnit.unit

theorem supports_once (hl : l ∈ D) : Supports (↑D : Set A) (once l) :=
  supported hl fun π _ => Tree.smul_ret π PUnit.unit

theorem supports_spin (hl : l ∈ D) : Supports (↑D : Set A) (spin l) :=
  supported hl fun π _ => Tree.smul_bot π

theorem supports_twice (hl : l ∈ D) : Supports (↑D : Set A) (twice l) :=
  supported hl fun π b => (smul_join π b ⊥).trans (congrArg _ (Tree.smul_bot π))

private abbrev Sched (A : Type) [DecidableEq A] [Infinite A] := St A (Std.modelD16 A).sig PUnit
private abbrev Erased (A : Type) [DecidableEq A] [Infinite A] := Tree (thrSig A (Std.modelD16 A).sig).R PUnit

variable {w : Heap A} {s : St A (Std.modelD16 A).sig PUnit}

private noncomputable abbrev branch (r : A → Code A) : A ⊕ PUnit.{1} → Erased A :=
  fun b => Tree.forget (Sum.elim (fun a => joinN a (r a)) (fun _ => Tree.ret .unit) b)

private noncomputable abbrev initial (l : A) (r : A → Code A) :=
  St.init (Tree.forget (spawn l r))

private noncomputable abbrev middle (l : A) (r : A → Code A) (a : A) :=
  ((initial l r).setTree Thr.main (branch r (.inl a))).addThr a (branch r (.inr .unit))

private noncomputable abbrev last (l : A) (r : A → Code A) (a : A) :=
  ((middle l r a).setTree Thr.main (Tree.forget (r a))).dropThr a

private theorem start_head (hs : Supports (↑D : Set A) (spawn l r)) :
    (initial l r).tree Thr.main = some (Tree.node ⟨.inr .fork, .unit⟩ (branch r)) :=
  (St.tree_init_main ⟨_, Tree.forget_supports hs⟩).trans (congrArg some (Tree.forget_node ..))

private theorem sub_supp {h : (thrSig A (Std.modelD16 A).sig).Act} {κ : (thrSig A (Std.modelD16 A).sig).R h → Erased A}
    (ht : s.tree Thr.main = some (Tree.node h κ)) (b : (thrSig A (Std.modelD16 A).sig).R h) : HasSupp (κ b) :=
  ⟨_, Tree.supports_node_sub (St.supports_tree (supp_supports s) ht) b⟩

private theorem middle_head (hs : Supports (↑D : Set A) (spawn l r)) (a : A) :
    (middle l r a).tree Thr.main = some (Tree.node ⟨.inr .join, a⟩ fun _ => Tree.forget (r a)) := by
  unfold middle
  rw [St.tree_addThr_of_ne (by simp [Thr.main]),
    St.tree_setTree_self (St.main_mem_threads _) (sub_supp (start_head hs) (.inl a))]
  exact congrArg some (Tree.forget_node ..)

private theorem child_head (hs : Supports (↑D : Set A) (spawn l r)) (a : A) :
    (middle l r a).tree (.inl a) = some (Tree.ret .unit) :=
  (St.tree_addThr_self _ _ (sub_supp (start_head hs) (.inr .unit))).trans (congrArg some (Tree.forget_ret _))

private theorem middle_ready (hs : Supports (↑D : Set A) (spawn l r)) (a : A) :
    (middle l r a).JoinReady a :=
  St.joinReady_iff.mpr ⟨St.mode_addThr_self .., _, child_head hs a, ended_ret _⟩

private theorem last_head (hs : Supports (↑D : Set A) (spawn l r)) (a : A) :
    (last l r a).tree Thr.main = some (Tree.forget (r a)) := by
  unfold last
  rw [St.tree_dropThr_of_ne (by simp [Thr.main])]
  exact St.tree_setTree_self (St.main_mem_threads _) (sub_supp (middle_head hs a) .unit)

private theorem last_threads (l : A) (r : A → Code A) (a : A) : (last l r a).threads = {Thr.main} := by
  simp [last, middle, initial, St.threads_dropThr, St.threads_setTree, St.threads_addThr,
    St.threads_init, Thr.main]

private theorem two_steps (hs : Supports (↑D : Set A) (spawn l r)) :
    ∃ a, M.PoolStep (initial l r) w {a} (middle l r a) w ∧ M.PoolStep (middle l r a) w ∅ (last l r a) w := by
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (supp (𝔸 := A) (initial l r) ∪ supp w)
  simp only [Finset.mem_union, not_or] at ha
  exact ⟨a, .fork (start_head hs) ha.1 ha.2, .join (middle_head hs a) (middle_ready hs a)⟩

private theorem last_done (hs : Supports (↑D : Set A) (spawn l r))
    (hr : Tree.forget (r a) = Tree.ret .unit) : (last l r a).Done .unit := by
  have head := (last_head hs a).trans (congrArg some hr)
  refine St.done_iff.mpr ⟨head, fun i c hi => ?_⟩
  have h := St.mem_threads.mpr ⟨c, hi⟩
  rw [last_threads, Finset.mem_singleton] at h
  rw [h, head, Option.some.injEq] at hi
  exact hi ▸ ended_ret _

theorem exits_once (l : A) (w : Heap A) :
    ∃ o, M.withSched.ExitsTo (run (St.init (Tree.forget (once l)))) w o := by
  let r : A → Code A := fun _ => Tree.ret .unit
  have hs : Supports (↑({l} : Finset A) : Set A) (spawn l r) := supports_once (Finset.mem_singleton_self l)
  obtain ⟨a, fork, join⟩ := two_steps (M := M) (w := w) hs
  have done : (last l r a).Done .unit := last_done hs (Tree.forget_ret _)
  have ex := Machine.exits_of_poolExits (.step fork (.step join (.done done)))
  exact ⟨_, _, _, _, ex, rfl⟩

theorem faults_twice (eqv : M.Equivariant) (l : A) (w : Heap A) :
    M.withSched.Faults (run (St.init (Tree.forget (twice l)))) w := by
  let r : A → Code A := fun a => joinN a ⊥
  have hs : Supports (↑({l} : Finset A) : Set A) (spawn l r) := supports_twice (Finset.mem_singleton_self l)
  obtain ⟨a, fork, join⟩ := two_steps (M := M) (w := w) hs
  have head : (last l r a).tree Thr.main = some (Tree.node ⟨.inr .join, a⟩ fun _ =>
      Tree.forget (⊥ : Code A)) := (last_head hs a).trans (congrArg some (Tree.forget_node ..))
  have gone : ¬ (last l r a).Joinable a := by
    rw [St.joinable_iff, last, St.mode_dropThr_self]
    simp
  exact (Machine.faults_run_iff eqv).mpr
    ⟨_, _, .step fork (.step join (.refl _ _)), .join head gone⟩

/-- With a terminal continuation after the join these three phases exhaust
every scheduler prefix, for every choice of fresh name. -/
private inductive Phase (l : A) (r : A → Code A) : Sched A → Prop
  | start : Phase l r (initial l r)
  | fork (a : A) : Phase l r (middle l r a)
  | join (a : A) : Phase l r (last l r a)

private def Terminal (r : A → Code A) :=
  ∀ a, Tree.forget (r a) = Tree.ret .unit ∨ Tree.forget (r a) = ⊥

private theorem node_phase (hs : Supports (↑D : Set A) (spawn l r)) (hf : Terminal r)
    (h : Phase l r s) {i : Thr A} {e : (thrSig A (Std.modelD16 A).sig).Act}
    {κ : (thrSig A (Std.modelD16 A).sig).R e → Erased A}
    (ht : s.tree i = some (Tree.node e κ)) :
    i = Thr.main ∧
      ((s = initial l r ∧ Tree.node e κ = Tree.node ⟨.inr .fork, .unit⟩ (branch r)) ∨
       ∃ a, s = middle l r a ∧ Tree.node e κ = Tree.node ⟨.inr .join, a⟩ fun _ => Tree.forget (r a)) := by
  have hi := St.mem_threads.mpr ⟨_, ht⟩
  cases h with
  | start =>
    rw [initial, St.threads_init, Finset.mem_singleton] at hi
    subst i
    exact ⟨rfl, .inl ⟨rfl, Option.some.inj (ht.symm.trans (start_head hs))⟩⟩
  | fork a =>
    rw [middle, St.threads_addThr, St.threads_setTree, initial, St.threads_init,
      Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact (Tree.ret_ne_node _ _ _ (Option.some.inj ((child_head hs a).symm.trans ht))).elim
    · exact ⟨rfl, .inr ⟨a, rfl, Option.some.inj (ht.symm.trans (middle_head hs a))⟩⟩
  | join a =>
    rw [last_threads, Finset.mem_singleton] at hi
    rw [hi, last_head hs a, Option.some.injEq] at ht
    rcases hf a with hr | hb
    · exact (Tree.ret_ne_node _ _ _ (hr.symm.trans ht)).elim
    · exact (Tree.bot_ne_node _ _ (hb.symm.trans ht)).elim

private theorem phase_step (hs : Supports (↑D : Set A) (spawn l r)) (hf : Terminal r)
    (h : Phase l r s) {s' : Sched A} {v : Heap A} (st : M.PoolStep s w B s' v) : Phase l r s' := by
  cases st with
  | base ht _ _ | detach ht _ | newlock ht _ _ | acquire ht _ | release ht _ | destroy ht _ =>
    obtain ⟨_, ⟨_, e⟩ | ⟨_, _, e⟩⟩ := node_phase hs hf h ht <;>
      cases Tree.node_kind_eq e
  | fork ht _ _ =>
    obtain ⟨rfl, ⟨rfl, e⟩ | ⟨_, _, e⟩⟩ := node_phase hs hf h ht
    · rw [Tree.node_inj e]
      exact .fork _
    · cases Tree.node_kind_eq e
  | join ht _ =>
    obtain ⟨rfl, ⟨_, e⟩ | ⟨a, rfl, e⟩⟩ := node_phase hs hf h ht
    · cases Tree.node_kind_eq e
    · cases Tree.node_act_inj e
      rw [Tree.node_inj e]
      exact .join _

private theorem phase_nofault (hs : Supports (↑D : Set A) (spawn l r)) (hf : Terminal r)
    (h : Phase l r s) : ¬ M.PoolFault s w := by
  intro bad
  cases bad with
  | base ht _ | detach ht _ | acquire ht _ | release ht _ | destroy ht _ =>
    obtain ⟨_, ⟨_, e⟩ | ⟨_, _, e⟩⟩ := node_phase hs hf h ht <;>
      cases Tree.node_kind_eq e
  | join ht bad =>
    obtain ⟨_, ⟨_, e⟩ | ⟨a, rfl, e⟩⟩ := node_phase hs hf h ht
    · cases Tree.node_kind_eq e
    · cases Tree.node_act_inj e
      exact bad (St.joinable_iff.mpr (St.mode_addThr_self ..))

private theorem preserves_phase (hs : Supports (↑D : Set A) (spawn l r)) (hf : Terminal r)
    {s' : Sched A} {v : Heap A} (path : M.PoolReaches s w s' v) (h : Phase l r s) : Phase l r s' := by
  induction path with
  | refl => exact h
  | step st _ ih => exact ih (phase_step hs hf h st)

private theorem terminal_nofault (eqv : M.Equivariant) (hs : Supports (↑D : Set A) (spawn l r))
    (hf : Terminal r) : ¬ M.withSched.Faults (run (initial l r)) w := by
  rw [Machine.faults_run_iff eqv]
  rintro ⟨_, _, path, bad⟩
  exact phase_nofault hs hf (preserves_phase hs hf path .start) bad

theorem nofault_once (eqv : M.Equivariant) (l : A) (w : Heap A) :
    ¬ M.withSched.Faults (run (St.init (Tree.forget (once l)))) w :=
  terminal_nofault eqv (supports_once (Finset.mem_singleton_self l)) fun _ => .inl (Tree.forget_ret _)

theorem nofault_spin (eqv : M.Equivariant) (l : A) (w : Heap A) :
    ¬ M.withSched.Faults (run (St.init (Tree.forget (spin l)))) w :=
  terminal_nofault eqv (supports_spin (Finset.mem_singleton_self l)) fun _ => .inr Tree.forget_bot

private theorem spin_never_done (hs : Supports (↑D : Set A) (spawn l r))
    (hb : ∀ a, Tree.forget (r a) = ⊥) (h : Phase l r s) {x : PUnit} : ¬ s.Done x := by
  intro done
  have main := (St.done_iff.mp done).1
  cases h with
  | start => exact Tree.ret_ne_node _ _ _ (Option.some.inj (main.symm.trans (start_head hs)))
  | fork a => exact Tree.ret_ne_node _ _ _ (Option.some.inj (main.symm.trans (middle_head hs a)))
  | join a =>
    rw [last_head hs a, hb] at main
    exact Tree.bot_ne_ret _ (Option.some.inj main)

private theorem no_exits (hs : Supports (↑D : Set A) (spawn l r)) (hb : ∀ a, Tree.forget (r a) = ⊥)
    {x : PUnit} {v : Heap A} (ex : M.PoolExits s w B x v) (h : Phase l r s) : False := by
  induction ex with
  | done hx => exact spin_never_done hs hb h hx
  | step st _ ih => exact ih (phase_step hs (fun a => .inr (hb a)) h st)

theorem no_exit_spin (eqv : M.Equivariant) (l : A) (w : Heap A) (o : Res A (PUnit × Heap A)) :
    ¬ M.withSched.ExitsTo (run (St.init (Tree.forget (spin l)))) w o := by
  rw [Machine.exitsTo_run_iff eqv]
  rintro ⟨_, _, _, ex, _⟩
  exact no_exits (supports_spin (Finset.mem_singleton_self l)) (fun _ => Tree.forget_bot) ex .start

private theorem phase_progress (hs : Supports (↑D : Set A) (spawn l r)) (hf : Terminal r)
    (h : Phase l r s) : ¬ M.PoolStuck s w := by
  rintro (⟨hn, hd⟩ | ⟨_, _, _, _, ht, _⟩)
  · cases h with
    | start => exact hd _ ⟨_, start_head hs, St.enabledT_fork _ _⟩
    | fork a =>
      have step : M.PoolStep (middle l r a) w ∅ (last l r a) w :=
        .join (middle_head hs a) (middle_ready hs a)
      obtain ⟨i, en⟩ := step.enabled
      exact hd i en
    | join a =>
      rcases hf a with hr | hb
      · exact hn ⟨_, last_done hs hr⟩
      · exact hd _ ⟨_, (last_head hs a).trans (congrArg some hb), St.enabledT_bot _⟩
  · obtain ⟨_, ⟨_, e⟩ | ⟨_, _, e⟩⟩ := node_phase hs hf h ht <;> cases Tree.node_kind_eq e

private theorem terminal_nonblocking (eqv : M.Equivariant) (hs : Supports (↑D : Set A) (spawn l r))
    (hf : Terminal r) : ¬ M.withSched.Blocked (run (initial l r)) w := by
  rw [Machine.blocked_run_iff eqv]
  rintro ⟨_, _, path, stuck⟩
  exact phase_progress hs hf (preserves_phase hs hf path .start) stuck

theorem nonblocking_once (eqv : M.Equivariant) (l : A) (w : Heap A) :
    ¬ M.withSched.Blocked (run (St.init (Tree.forget (once l)))) w :=
  terminal_nonblocking eqv (supports_once (Finset.mem_singleton_self l)) fun _ => .inl (Tree.forget_ret _)

theorem nonblocking_spin (eqv : M.Equivariant) (l : A) (w : Heap A) :
    ¬ M.withSched.Blocked (run (St.init (Tree.forget (spin l)))) w :=
  terminal_nonblocking eqv (supports_spin (Finset.mem_singleton_self l)) fun _ => .inr Tree.forget_bot

theorem diverges_spin (eqv : M.Equivariant) (l : A) (w : Heap A) :
    M.withSched.Diverges (run (St.init (Tree.forget (spin l)))) w := by
  let r : A → Code A := fun _ => ⊥
  have hs : Supports (↑({l} : Finset A) : Set A) (spawn l r) := supports_spin (Finset.mem_singleton_self l)
  obtain ⟨a, fork, join⟩ := two_steps (M := M) (w := w) hs
  have bot : .diverge ∈ DeadlockOutcomes.pool M (last l r a) w :=
    DeadlockOutcomes.pool_unfold.mpr (.inl ⟨_, (last_head hs a).trans (congrArg some Tree.forget_bot)⟩)
  exact (Machine.diverges_run_iff eqv).mpr (DeadlockOutcomes.prepend fork (DeadlockOutcomes.prepend join bot))

end Proofs

end SSA.Refinement.SchedulerAdequacy.ReturningChild
