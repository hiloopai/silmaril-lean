module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Races.Defs
public import Iris.ProgramLogic.Adequacy

import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Thms
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Races.Readiness

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Races

open Silmaril.Semantics.Rust.RustBelt.CPS
open Silmaril.Semantics.Rust.RustBelt.Operational (Access Location LockState NonracingAccesses)
open Iris.ProgramLogic

private theorem schedule_head {before after : List Expr} {context : Context}
    {e result : Expr} {heap next : Heap} {children : List Expr}
    (step : HeadStep e heap result next children) :
    Language.ErasedStep (before ++ context.fill e :: after, heap)
      (before ++ context.fill result :: after ++ children, next) :=
  ⟨[], .atomic (iris_primStep_iff.mpr ⟨rfl, .fill context step⟩) before after⟩

theorem safe_not_reduce_to_stuck {threads : List Expr} {heap : Heap} {e : Expr}
    {context : Context} (safe : Safe (threads, heap)) (mem : context.fill e ∈ threads) :
    HeadReducesWithoutFault e heap := by
  intro _ next children step rfl
  obtain ⟨before, after, rfl⟩ := List.append_of_mem mem
  have path : Reaches (before ++ context.fill e :: after, heap)
      (before ++ context.fill Expr.stuck :: after ++ children, next) :=
    .single (schedule_head step)
  have progress := safe _ path (context.fill Expr.stuck) (by simp)
  have stuck := iris_stuck_fill context next
  rcases progress with isValue | ⟨obs, result, finish, spawned, reduces⟩
  · simp [stuck.1] at isValue
  · exact stuck.2 obs result finish spawned reduces

theorem safe_step_not_reduce_to_stuck {threads : List Expr} {heap next : Heap}
    {e result : Expr} {children : List Expr} {context : Context}
    (safe : Safe (threads, heap)) (mem : context.fill e ∈ threads)
    (step : HeadStep e heap result next children) : HeadReducesWithoutFault result next := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem mem
  have post : Safe (before ++ context.fill result :: after ++ children, next) :=
    fun _ path => safe _ (path.head (schedule_head step))
  exact safe_not_reduce_to_stuck post (context := context) (by simp)

private theorem ready_of_safe {threads : List Expr} {e : Expr} {heap accessHeap : Heap}
    {a : Access} {l : Location} {context : Context}
    (access : NextAccessHead e accessHeap a l) (safe : Safe (threads, heap))
    (mem : context.fill e ∈ threads) : HeadReducible e heap ∧ HeadReducesWithoutFault e heap := by
  refine ⟨?_, safe_not_reduce_to_stuck safe mem⟩
  rcases safe _ .refl _ mem with isValue | red
  · have none : (context.fill e).toValue = none :=
      Language.Context.toVal_eq_none_fill (K := EvContext.fill context) (e := e)
        (next_access_head_not_value access)
    change (context.fill e).toValue.isSome = true at isValue
    simp [none] at isValue
  · exact next_access_head_reducible_ctx access red

private theorem allowed_after_acquire {e other : Expr} {heap : Heap} {a b : Access}
    {l : Location} (access : NextAccessHead e heap a l) (rival : NextAccessHead other heap b l)
    (red : HeadReducible e heap)
    (post : ∀ result next children, HeadStep e heap result next children →
      HeadReducible other next ∧ HeadReducesWithoutFault other next) :
    (a = (.read, .na1) → ∃ n, AccessAllowsLock b (.rst (n + 1))) ∧
    (a = (.write, .na1) → AccessAllowsLock b .wst) := by
  obtain ⟨_, _, _, step⟩ := red
  constructor
  · intro eq
    cases access <;> cases eq
    cases step with
    | control control => cases control
    | readNa1 lookup =>
      have h := HeadStep.readNa1 lookup
      obtain ⟨_, cell, allows⟩ := next_access_head_reducible_state
        (next_access_head_na1_concurrent_step .read h rival) (post _ _ _ h).1 (post _ _ _ h).2
      simp [Heap.set] at cell
      cases cell
      exact ⟨_, allows⟩
  · intro eq
    cases access <;> cases eq
    cases step with
    | control control => cases control
    | writeNa1 value lookup =>
      have h := HeadStep.writeNa1 value lookup
      obtain ⟨_, cell, allows⟩ := next_access_head_reducible_state
        (next_access_head_na1_concurrent_step (.write value) h rival) (post _ _ _ h).1 (post _ _ _ h).2
      simp [Heap.set] at cell
      cases cell
      exact allows

private theorem free_blocks_access {e other : Expr} {heap : Heap} {a b : Access}
    {l : Location} (access : NextAccessHead e heap a l) (rival : NextAccessHead other heap b l)
    (red : HeadReducible e heap)
    (post : ∀ result next children, HeadStep e heap result next children → HeadReducible other next)
    (isFree : a.1 = .free) : False := by
  cases a with
  | mk kind order =>
    cases isFree
    obtain ⟨_, _, _, step⟩ := red
    exact next_access_head_free_concurrent_step access step rival (post _ _ _ step)

private theorem no_two_write_finishes {e other : Expr} {heap : Heap} {a b : Access}
    {l : Location} (access : NextAccessHead e heap a l) (rival : NextAccessHead other heap b l)
    (red : HeadReducible e heap)
    (post : ∀ result next children, HeadStep e heap result next children → HeadReducible other next)
    (aeq : a = (.write, .na2)) (beq : b = (.write, .na2)) : False := by
  obtain ⟨_, _, _, step⟩ := red
  cases access <;> cases aeq
  cases rival <;> cases beq
  cases step with
  | control control => cases control
  | writeNa2 value lookup =>
    obtain ⟨_, _, _, rivalStep⟩ := post _ _ _ (.writeNa2 value lookup)
    cases rivalStep with
    | control control => cases control
    | writeNa2 _ lookup' => simp [Heap.set] at lookup'

private theorem compatible {a b : Access} {lock : LockState}
    (ha : AccessAllowsLock a lock) (hb : AccessAllowsLock b lock)
    (noFree₁ : a.1 ≠ .free) (noFree₂ : b.1 ≠ .free)
    (read₁ : a = (.read, .na1) → ∃ n, AccessAllowsLock b (.rst (n + 1)))
    (read₂ : b = (.read, .na1) → ∃ n, AccessAllowsLock a (.rst (n + 1)))
    (write₁ : a = (.write, .na1) → AccessAllowsLock b .wst)
    (write₂ : b = (.write, .na1) → AccessAllowsLock a .wst)
    (finishes : a = (.write, .na2) → b = (.write, .na2) → False) :
    NonracingAccesses a b := by
  obtain ⟨kind₁, order₁⟩ := a
  obtain ⟨kind₂, order₂⟩ := b
  cases kind₁ <;> cases kind₂ <;> cases order₁ <;> cases order₂ <;> cases lock <;>
    simp_all [AccessAllowsLock, NonracingAccesses]

private theorem ready_pair_nonracing {e other : Expr} {heap : Heap} {a b : Access}
    {l : Location} (access : NextAccessHead e heap a l) (rival : NextAccessHead other heap b l)
    (ready₁ : HeadReducible e heap ∧ HeadReducesWithoutFault e heap)
    (ready₂ : HeadReducible other heap ∧ HeadReducesWithoutFault other heap)
    (post₁ : ∀ result next children, HeadStep e heap result next children →
      HeadReducible other next ∧ HeadReducesWithoutFault other next)
    (post₂ : ∀ result next children, HeadStep other heap result next children →
      HeadReducible e next ∧ HeadReducesWithoutFault e next) : NonracingAccesses a b := by
  obtain ⟨_, lookup₁, allow₁⟩ := next_access_head_reducible_state access ready₁.1 ready₁.2
  obtain ⟨_, lookup₂, allow₂⟩ := next_access_head_reducible_state rival ready₂.1 ready₂.2
  rw [lookup₁] at lookup₂
  cases lookup₂
  obtain ⟨read₁, write₁⟩ := allowed_after_acquire access rival ready₁.1 post₁
  obtain ⟨read₂, write₂⟩ := allowed_after_acquire rival access ready₂.1 post₂
  have red₁ := fun result next children step => (post₁ result next children step).1
  have red₂ := fun result next children step => (post₂ result next children step).1
  exact compatible allow₁ allow₂
    (free_blocks_access access rival ready₁.1 red₁)
    (free_blocks_access rival access ready₂.1 red₂)
    read₁ read₂ write₁ write₂ (no_two_write_finishes access rival ready₁.1 red₁)

theorem safe_nonracing {threads : List Expr} {heap : Heap} (safe : Safe (threads, heap)) :
    NonracingThreadpool threads heap := by
  intro l a b next
  obtain ⟨before, _, between, _, after, rfl, ⟨K₁, e₁, access₁, rfl⟩,
    ⟨K₂, e₂, access₂, rfl⟩⟩ := next
  apply ready_pair_nonracing access₁ access₂
    (ready_of_safe access₁ safe (context := K₁) (by simp))
    (ready_of_safe access₂ safe (context := K₂) (by simp))
  · intro result next children step
    have post : Safe (before ++ K₁.fill result :: (between ++ K₂.fill e₂ :: after) ++ children, next) :=
      fun _ path => safe _ (path.head (schedule_head step))
    exact ready_of_safe access₂ post (context := K₂) (by simp)
  · intro result next children step
    have sched := schedule_head (before := before ++ K₁.fill e₁ :: between) (after := after)
      (context := K₂) step
    have post : Safe (before ++ K₁.fill e₁ :: (between ++ K₂.fill result :: after ++ children), next) :=
      fun _ path => safe _ (path.head (by simpa [List.append_assoc] using sched))
    exact ready_of_safe access₁ post (context := K₁) (by simp)

theorem safe_reachable_nonracing {initial reached : Config} (safe : Safe initial)
    (reach : Reaches initial reached) : NonracingThreadpool reached.1 reached.2 :=
  safe_nonracing (fun cfg path => safe cfg (reach.trans path))

theorem adequate_nonracing {e : Expr} {heap : Heap} {post : Value → Heap → Prop}
    (adequacy : Iris.ProgramLogic.adequate .NotStuck e heap post)
    {reached : Config} (reach : Reaches ([e], heap) reached) :
    NonracingThreadpool reached.1 reached.2 :=
  safe_reachable_nonracing
    (fun cfg path thread mem => adequacy.adequate_not_stuck cfg.1 cfg.2 thread rfl path mem) reach

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Races
