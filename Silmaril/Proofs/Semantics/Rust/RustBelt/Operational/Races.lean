module

public import Silmaril.Semantics.Rust.RustBelt.Operational.Defs
import Init.Omega
import Lean.Elab.Tactic.Grind

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.Operational

open Silmaril.Semantics.Rust.RustBelt.Operational

private theorem lookup_set_same (heap : Heap) (l : Location) (cell : Cell) :
    heap.set l cell l = some cell := by simp [Heap.set]

private theorem lookup_free (heap : Heap) (l : Location) (n i : Int)
    (lo : 0 ≤ i) (hi : i < n) : heap.freeMem l n (l.shift i) = none := by
  have h : l.offset + i - l.offset = i := by omega
  simp [Heap.freeMem, InRange, Location.shift, h, lo, hi]

private theorem safe_at {cfg : Config} (hs : Safe cfg) {e : Expr} (hm : e ∈ cfg.1) :
    NotStuck e cfg.2 :=
  hs cfg (.refl cfg) e hm

private theorem safe_after {cfg cfg' : Config} (hs : Safe cfg) (h : PoolStep cfg cfg') :
    Safe cfg' :=
  fun _ reach => hs _ (.step h reach)

private theorem stuck_not_safe {heap : Heap} : ¬ NotStuck .stuck heap := by
  rintro (h | ⟨_, _, _, h⟩)
  · cases h
  · cases h

/-- An access can step and each of its immediate outcomes avoids the explicit CAS fault. -/
private def Ready (e : Expr) (heap : Heap) : Prop :=
  Reducible e heap ∧ ∀ e' heap' children, HeadStep e heap e' heap' children → e' ≠ .stuck

private theorem ready_of_safe {before after : List Expr} {e : Expr} {heap : Heap}
    (value : e.toValue = none) (safe : Safe (before ++ e :: after, heap)) : Ready e heap := by
  refine ⟨?_, ?_⟩
  · rcases safe_at safe (by simp : e ∈ before ++ e :: after) with h | h
    · simp [value] at h
    · exact h
  · intro _ _ _ h rfl
    exact stuck_not_safe (safe_at (safe_after safe (.schedule h))
      (by simp : Expr.stuck ∈ before ++ .stuck :: after ++ _))

private theorem access_not_value {e : Expr} {heap : Heap} {a : Access} {l : Location}
    (h : NextAccess e heap a l) : e.toValue = none := by
  cases h <;> rfl

/-- Guards common to the rules for each access kind and order. A free only requires
the target cell to be present here. Its full-block precondition is in `HeadStep.free`. -/
private def Allows : Access → LockState → Prop
  | (.read, .sc), .rst _ | (.read, .na1), .rst _ => True
  | (.read, .na2), .rst n => 0 < n
  | (.write, .sc), .rst n | (.write, .na1), .rst n => n = 0
  | (.write, .na2), .wst | (.free, _), _ => True
  | _, _ => False

private theorem access_requires_lock {e : Expr} {heap : Heap} {a : Access} {l : Location}
    (ha : NextAccess e heap a l) (ready : Ready e heap) :
    ∃ c, heap l = some c ∧ Allows a c.lock := by
  obtain ⟨⟨e', heap', children, hs⟩, avoids⟩ := ready
  cases ha with
  | read => cases hs <;> exact ⟨_, by assumption, by simp [Allows]⟩
  | write => cases hs <;> exact ⟨_, by assumption, by simp [Allows]⟩
  | casFail => cases hs <;> exact ⟨_, by assumption, by simp [Allows]⟩
  | casSuc lookup eq =>
    rename_i lock expected replacement old
    cases lock with
    | wst => cases hs <;> grind
    | rst n =>
      have zero : n = 0 := by
        by_cases hn : n = 0
        · exact hn
        · exact False.elim (avoids _ _ _ (.casStuck lookup (Nat.pos_of_ne_zero hn) eq) rfl)
      exact ⟨_, lookup, zero⟩
  | free lo hi =>
    cases hs with
    | free _ valid =>
      have present := (valid _).mpr ⟨lo, hi⟩
      cases h : heap _ <;> simp_all [Allows]

private theorem step_needs_cell {e : Expr} {heap heap' : Heap} {a : Access} {l : Location}
    (ha : NextAccess e heap a l) (reducible : Reducible e heap') : (heap' l).isSome := by
  obtain ⟨_, _, _, hs⟩ := reducible
  cases ha with
  | read => cases hs <;> simp [*]
  | write => cases hs <;> simp [*]
  | casFail => cases hs <;> simp [*]
  | casSuc => cases hs <;> simp [*]
  | free lo hi =>
    cases hs with
    | free _ valid => exact (valid _).mpr ⟨lo, hi⟩

private theorem free_blocks_access {e other : Expr} {heap : Heap}
    {a b : Access} {l : Location} (ha : NextAccess e heap a l) (hb : NextAccess other heap b l)
    (isFree : a.1 = .free) (ready : Ready e heap)
    (post : ∀ e' heap' children, HeadStep e heap e' heap' children → Ready other heap') : False := by
  cases ha with
  | read | write | casFail | casSuc => cases isFree
  | free lo hi =>
    rename_i n base i
    obtain ⟨⟨_, _, _, hs⟩, _⟩ := ready
    cases hs with
    | free pos valid =>
      have notMissing := step_needs_cell hb (post _ _ _ (.free pos valid)).1
      rw [lookup_free _ base n i lo hi] at notMissing
      cases notMissing

private theorem preserves_missing {heap : Heap} {l p : Location} {c : Cell}
    (present : (heap l).isSome) (missing : heap p = none) :
    heap.set l c p = none := by
  by_cases h : p = l
  · subst p
    simp [missing] at present
  · simp [Heap.set, h, missing]

/-- Lock-only changes preserve the old payload and the domain, so another CAS keeps
its possible read and write classifications, including dangling-pointer comparisons. -/
private theorem next_access_after_lock {e : Expr} {heap : Heap} {a : Access}
    {l : Location} {lock lock' : LockState} {v : Literal}
    (lookup : heap l = some ⟨lock, v⟩) (ha : NextAccess e heap a l) :
    NextAccess e (heap.set l ⟨lock', v⟩) a l := by
  have present : (heap l).isSome := by simp [lookup]
  cases ha with
  | read => exact .read
  | write => exact .write
  | free lo hi => exact .free lo hi
  | casFail other ne =>
    rw [lookup] at other
    cases other
    exact .casFail (lookup_set_same ..) ne
  | casSuc other eq =>
    rw [lookup] at other
    cases other
    refine .casSuc (lookup_set_same ..) ?_
    cases eq with
    | intRefl => exact .intRefl _
    | locRefl => exact .locRefl _
    | locUnallocL missing => exact .locUnallocL (preserves_missing present missing)
    | locUnallocR missing => exact .locUnallocR (preserves_missing present missing)

private theorem allowed_after_acquire {e other : Expr} {heap : Heap} {a b : Access}
    {l : Location} (ha : NextAccess e heap a l) (hb : NextAccess other heap b l)
    (ready : Ready e heap)
    (post : ∀ e' heap' children, HeadStep e heap e' heap' children → Ready other heap') :
    (a = (.read, .na1) → ∃ n, Allows b (.rst (n + 1))) ∧
    (a = (.write, .na1) → Allows b .wst) := by
  obtain ⟨⟨_, _, _, hs⟩, _⟩ := ready
  constructor
  · intro eq
    cases ha <;> cases eq
    cases hs with
    | readNa1 lookup =>
      have step := HeadStep.readNa1 lookup
      obtain ⟨_, h, allow⟩ :=
        access_requires_lock (next_access_after_lock lookup hb) (post _ _ _ step)
      rw [lookup_set_same] at h
      cases h
      exact ⟨_, allow⟩
  · intro eq
    cases ha <;> cases eq
    cases hs with
    | writeNa1 lookup =>
      obtain ⟨_, h, allow⟩ :=
        access_requires_lock (next_access_after_lock lookup hb) (post _ _ _ (.writeNa1 lookup))
      rw [lookup_set_same] at h
      cases h
      exact allow

private theorem no_two_write_finishes {e other : Expr} {heap : Heap} {a b : Access}
    {l : Location} (ha : NextAccess e heap a l) (hb : NextAccess other heap b l)
    (ready : Ready e heap)
    (post : ∀ e' heap' children, HeadStep e heap e' heap' children → Ready other heap')
    (aeq : a = (.write, .na2)) (beq : b = (.write, .na2)) : False := by
  obtain ⟨⟨_, _, _, hs⟩, _⟩ := ready
  cases ha <;> cases aeq
  cases hb <;> cases beq
  cases hs with
  | writeNa2 lookup =>
    obtain ⟨⟨_, _, _, hs⟩, _⟩ := post _ _ _ (HeadStep.writeNa2 lookup)
    cases hs with
    | writeNa2 lookup' => simp [Heap.set] at lookup'

private theorem compatible {a b : Access} {lock : LockState}
    (ha : Allows a lock) (hb : Allows b lock)
    (nfa : a.1 ≠ .free) (nfb : b.1 ≠ .free)
    (ra : a = (.read, .na1) → ∃ n, Allows b (.rst (n + 1)))
    (rb : b = (.read, .na1) → ∃ n, Allows a (.rst (n + 1)))
    (wa : a = (.write, .na1) → Allows b .wst)
    (wb : b = (.write, .na1) → Allows a .wst)
    (noWW : a = (.write, .na2) → b = (.write, .na2) → False) :
    NonracingAccesses a b := by
  obtain ⟨ak, ao⟩ := a
  obtain ⟨bk, bo⟩ := b
  cases ak <;> cases bk <;> cases ao <;> cases bo <;> cases lock <;>
    simp_all [Allows, NonracingAccesses]

private theorem ready_pair_nonracing {e other : Expr} {heap : Heap} {a b : Access}
    {l : Location} (ha : NextAccess e heap a l) (hb : NextAccess other heap b l)
    (ready₁ : Ready e heap) (ready₂ : Ready other heap)
    (post₁ : ∀ e' heap' children, HeadStep e heap e' heap' children → Ready other heap')
    (post₂ : ∀ e' heap' children, HeadStep other heap e' heap' children → Ready e heap') :
    NonracingAccesses a b := by
  obtain ⟨c, lookup, allow₁⟩ := access_requires_lock ha ready₁
  obtain ⟨d, lookup', allow₂⟩ := access_requires_lock hb ready₂
  rw [lookup] at lookup'
  cases lookup'
  obtain ⟨read₁, write₁⟩ := allowed_after_acquire ha hb ready₁ post₁
  obtain ⟨read₂, write₂⟩ := allowed_after_acquire hb ha ready₂ post₂
  exact compatible allow₁ allow₂
    (fun h => free_blocks_access ha hb h ready₁ post₁)
    (fun h => free_blocks_access hb ha h ready₂ post₂)
    read₁ read₂ write₁ write₂ (no_two_write_finishes ha hb ready₁ post₁)

theorem safe_nonracing {threads : List Expr} {heap : Heap} (safe : Safe (threads, heap)) :
    NonracingThreadpool threads heap := by
  intro l a b next
  obtain ⟨before, e₁, between, e₂, after, rfl, access₁, access₂⟩ := next
  have safe₂ : Safe (((before ++ e₁ :: between) ++ e₂ :: after), heap) := by
    simpa [List.append_assoc] using safe
  apply ready_pair_nonracing access₁ access₂
    (ready_of_safe (access_not_value access₁) (before := before)
      (after := between ++ e₂ :: after) safe)
    (ready_of_safe (access_not_value access₂) (before := before ++ e₁ :: between)
      (after := after) safe₂)
  · intro e' h' children hs
    have post := safe_after safe (.schedule (before := before) (after := between ++ e₂ :: after) hs)
    apply ready_of_safe (access_not_value access₂)
      (before := before ++ e' :: between) (after := after ++ children)
    simpa [List.append_assoc] using post
  · intro e' h' children hs
    have post := safe_after safe₂ (.schedule (before := before ++ e₁ :: between) (after := after) hs)
    apply ready_of_safe (access_not_value access₁) (before := before)
      (after := between ++ e' :: after ++ children)
    simpa [List.append_assoc] using post

theorem safe_reachable_nonracing {initial : Config} (safe : Safe initial)
    {reached : Config} (reach : Reaches initial reached) :
    NonracingThreadpool reached.1 reached.2 := by
  have remaining : Safe reached := by
    induction reach with
    | refl => exact safe
    | step hs _ ih => exact ih (safe_after safe hs)
  exact safe_nonracing remaining

end Silmaril.Proofs.Semantics.Rust.RustBelt.Operational
