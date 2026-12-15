module

public import Silmaril.SSA.MemoryDialects.Litmus.Defs
import Silmaril.SSA.MemoryDialects.Ladder.Thms
import Silmaril.Proofs.SSA.MemoryDialects.Projection

/-! Kernel-checked separation of adjacent rungs and a safe lock/handle handoff. -/

public section
namespace Silmaril.Proofs.SSA.MemoryDialects
open Silmaril.SSA.MemoryDialects

variable {V : Type} [DecidableEq V] {s s' : World V} {es : List (Event V)}

private theorem issue_iff {e : Event V} : s.issue? e = some s' ↔ SCStep s e s' := by
  constructor
  · intro he
    cases e with
    | sync t op =>
      cases eq : s.control.step t op <;> simp [World.issue?, eq] at he
      subst s'
      exact .sync eq
    | cell t a k =>
      simp [World.issue?, Option.map_eq_some_iff] at he
      obtain ⟨⟨live, typed⟩, _, effect, rfl⟩ := he
      exact .cell live typed effect
  · intro step
    cases step with
    | sync ok => simp [World.issue?, ok]
    | cell live typed effect => simp [World.issue?, live, typed, effect]

theorem replay_iff : s.replay? es = some s' ↔ (sc V).Path s es s' := by
  constructor
  · intro eq
    induction es generalizing s with
    | nil => cases eq; exact .nil _
    | cons e es ih =>
      obtain ⟨_, he, tail⟩ := Option.bind_eq_some_iff.mp eq
      exact .visible (issue_iff.mp he) (ih tail)
  · intro run
    induction run with
    | nil => rfl
    | silent bad => exact False.elim bad
    | visible step _ ih => simp [World.replay?, issue_iff.mpr step, ih]

namespace Litmus
open Silmaril.SSA.MemoryDialects.Litmus
open Semantics.Brookes (Shuffle)

theorem sb_no_sc {es : List (Event Nat)} (shuffle : Shuffle left right es) :
    ¬ (scObs pool).feasible es := by
  rintro ⟨_, path⟩
  have he := replay_iff.mpr path
  have no : pool.replay? es = none := by
    unfold left right at shuffle
    cases shuffle <;> rename_i sh
    all_goals cases sh <;> rename_i sh
    all_goals cases sh <;> rename_i sh
    all_goals cases sh ; rename_i sh
    all_goals cases sh; rfl
  rw [no] at he
  contradiction

theorem sb_tso : ∃ last, (tsoObs pool).result sb last ∧ ¬ (scObs pool).completed .writes sb last := by
  let b := pool.embed.enqueue 0 0 1
  let c := b.enqueue 1 1 1
  have one : TSOStep pool.embed (.cell 0 0 (.write 1)) b :=
    .cell (v := 1) rfl rfl (by simp [Access.drains]) rfl
  have two : TSOStep b (.cell 0 1 (.read 0)) b :=
    .cell (v := 0) rfl rfl (by simp [Access.drains]) rfl
  have three : TSOStep b (.cell 1 1 (.write 1)) c :=
    .cell (v := 1) rfl rfl (by simp [Access.drains]) rfl
  have four : TSOStep c (.cell 1 0 (.read 0)) c :=
    .cell (v := 0) rfl rfl (by simp [Access.drains]) rfl
  have path : (tso Nat).Path pool.embed sb c :=
    .visible one (.visible two (.visible three (.visible four (.nil _))))
  obtain ⟨last, _, replay, empty⟩ := drain_path path
  refine ⟨last.shared, ⟨last, replay, empty, rfl⟩, ?_⟩
  have free : ¬ Race .writes sb := (raceFree_iff ..).mp (by decide)
  rw [Observations.completed_of_safe free]
  exact fun h => sb_no_sc (.left _ (.left _ (.right _ (.right _ .nil)))) ⟨_, h⟩

private theorem issue_clean {b z : Buffered Nat} {e : Event Nat} {es : List (Event Nat)}
    (empty : b.drained) (path : (tso Nat).Path b (e :: es) z) :
    ∃ mid, TSOStep b e mid ∧ (tso Nat).Path mid es z := by
  cases path with
  | visible step tail => exact ⟨_, step, tail⟩
  | silent step =>
    change Flush _ _ at step
    cases step with
    | head eq => rw [empty] at eq; contradiction

private theorem read_issue {b z : Buffered Nat} {t v : Nat}
    (step : TSOStep b (.cell t 0 (.read v)) z) : b.view t 0 = some v ∧ z = b := by
  cases step with
  | cell _ _ _ effect =>
    cases eq : b.view t 0 <;> simp_all [Access.effect, Buffered.after]

private theorem only_flush {z : Buffered Nat} (h : Flush (pool.embed.enqueue 0 0 1) z) :
    z = (pool.put 0 1).embed := by
  cases h with
  | @head t a v rest eq =>
    by_cases same : t = 0
    · subst t
      change [(0, 1)] = (a, v) :: rest at eq
      cases eq
      simp [Buffered.enqueue, World.embed, Function.update_idem]
    · simp [Buffered.enqueue, World.embed, same] at eq

theorem split_no_tso : ¬ (tsoObs pool).feasible splitRead := by
  rintro ⟨_, path⟩
  obtain ⟨_, issue, tail⟩ := issue_clean (fun _ => rfl) path
  cases issue with
  | cell _ _ _ effect =>
    change some 1 = _ at effect
    cases effect
    cases tail with
    | visible step =>
      have eq := (read_issue step).1
      change some 0 = some 1 at eq
      contradiction
    | silent flush more =>
      rw [only_flush flush] at more
      obtain ⟨_, load, last⟩ := issue_clean (fun _ => rfl) more
      rw [(read_issue load).2] at last
      obtain ⟨_, load, _⟩ := issue_clean (fun _ => rfl) last
      have eq := (read_issue load).1
      change some 1 = some 0 at eq
      contradiction

theorem split_ra : (raObs pool).result splitRead (pool.put 0 1) ∧
    ¬ (tsoObs pool).completed .writes splitRead (pool.put 0 1) := by
  let x : History.Write Nat := ⟨0, 1, 5⟩
  let s := History.initial pool
  let u := s.publish 0 x
  let v := u.acquire 1 (some x)
  have w : History.Step s (.cell 0 0 (.write 1)) u :=
    .write x rfl rfl rfl (by simp [s, History.initial]) (by simp [s, History.initial])
  have l : History.Step u (.cell 1 0 (.read 1)) v :=
    .read rfl rfl (.message (x := x) (.inl rfl) rfl
      (by simp [u, s, History.State.publish, History.initial]))
  have r : History.Step v (.cell 2 0 (.read 0)) v :=
    .read (src := none) rfl rfl (.initial
      (by simp [v, u, s, History.State.acquire, History.State.publish, History.initial]))
  refine ⟨⟨v, .visible w (.visible l (.visible r (.nil _))), rfl, ?_⟩, ?_⟩
  · exact History.reflects_insert (History.reflects_empty _) x (by simp)
  · have free : ¬ Race .writes splitRead := (raceFree_iff ..).mp (by decide)
    rw [Observations.completed_of_safe free]
    rintro ⟨b, path, _⟩
    exact split_no_tso ⟨b, path⟩

private theorem write_shape {r r' : History.State Nat} {t a v : Nat}
    (step : History.Step r (.cell t a (.write v)) r') :
    ∃ x, x.addr = a ∧ x.value = v ∧ r' = r.publish t x := by
  cases step with
  | write x => exact ⟨x, rfl, rfl, rfl⟩
  | direct bad => contradiction

private theorem read_source {r r' : History.State Nat} {t a v : Nat}
    (step : History.Step r (.cell t a (.read v)) r') :
    ∃ src, History.Source r.base.heap r.issued (r.known (.thread t)) a (some v) src ∧
      r' = r.acquire t src := by
  cases step with
  | read _ _ see => exact ⟨_, see, rfl⟩
  | direct bad => contradiction

private theorem ra_head {r r' : History.State Nat} {e : Event Nat} {log : List (Event Nat)}
    (path : (ra Nat).Path r (e :: log) r') :
    ∃ mid, History.Step r e mid ∧ (ra Nat).Path mid log r' := by
  cases path with
  | silent bad => exact False.elim bad
  | visible step tail => exact ⟨_, step, tail⟩

theorem messagePassing_no_ra : ¬ (raObs pool).feasible messagePassing := by
  rintro ⟨_, path⟩
  obtain ⟨_, first, tail⟩ := ra_head path
  obtain ⟨x, ax, vx, rfl⟩ := write_shape first
  obtain ⟨_, second, tail⟩ := ra_head tail
  obtain ⟨y, ay, vy, rfl⟩ := write_shape second
  obtain ⟨_, third, tail⟩ := ra_head tail
  obtain ⟨src, chooseFlag, rfl⟩ := read_source third
  have flag : src = some y := by
    generalize he : some 1 = val at chooseFlag
    cases chooseFlag with
    | initial => change some 1 = some 0 at he; contradiction
    | message has eq =>
      simp [History.State.publish, History.initial] at has
      rcases has with rfl | rfl
      · rfl
      · omega
  subst src
  obtain ⟨_, fourth, _⟩ := ra_head tail
  obtain ⟨_, chooseData, _⟩ := read_source fourth
  generalize he : some 0 = val at chooseData
  cases chooseData with
  | initial no =>
    apply no x _ ax
    simp [History.State.acquire, History.State.publish]
  | message has =>
    simp [History.State.acquire, History.State.publish, History.initial] at has
    rcases has with rfl | rfl <;> simp_all

theorem full_only (last : World Nat) :
    fullUB pool invented last ∧ ¬ (raObs pool).completed .writes invented last := by
  constructor
  · refine .inr ⟨[.cell 0 0 (.write 1)], .cell 1 0 (.read 1), _, [], rfl, .read .., ?_, ?_, ?_⟩
    · exact ⟨(pool.put 0 1).put 0 1, replay_iff.mp rfl⟩
    · exact (raceFree_iff ..).mp (by decide)
    · by_contra no
      have ok := (raceFree_iff ..).mpr no
      contradiction
  · rw [Observations.completed_of_safe ((raceFree_iff .writes invented).mp (by decide))]
    rintro ⟨_, path, _⟩
    obtain ⟨_, first, tail⟩ := ra_head path
    obtain ⟨x, _, value, rfl⟩ := write_shape first
    obtain ⟨_, second, _⟩ := ra_head tail
    obtain ⟨_, see, _⟩ := read_source second
    generalize he : some 42 = val at see
    cases see with
    | initial => change some 42 = some 0 at he; contradiction
    | message has =>
      simp [History.State.publish, History.initial] at has
      simp_all

theorem ww_only : (scObs pool).completed .writes writers start ∧
    ¬ (raObs pool).result writers start := by
  constructor
  · refine .inr ⟨[.cell 0 0 (.write 1)], .cell 1 0 (.write 1), _, [], rfl, .exact _, ?_, ?_, ?_⟩
    · exact ⟨(pool.put 0 1).put 0 1, replay_iff.mp rfl⟩
    · exact (raceFree_iff ..).mp (by decide)
    · by_contra no
      have ok := (raceFree_iff ..).mpr no
      contradiction
  · rintro ⟨_, path, ctrl, _⟩
    obtain ⟨_, first, tail⟩ := ra_head path
    obtain ⟨_, _, _, rfl⟩ := write_shape first
    obtain ⟨_, second, tail⟩ := ra_head tail
    obtain ⟨_, _, _, rfl⟩ := write_shape second
    cases tail with
    | silent bad => exact False.elim bad
    | nil =>
      have eq := congrArg (fun c => c.thread 1) ctrl
      change Thread.running = Thread.unused at eq
      contradiction

theorem handoff_owned (v : Nat) :
    Owns (fun _ => .thread 0) (handoff v) (fun _ => .thread 0) := by
  unfold handoff
  refine .cell rfl ?_
  refine .sync (fun _ => .inl rfl) ?_
  refine .sync (fun _ => .inl rfl) ?_
  refine .sync (fun _ => .inl rfl) ?_
  refine .cell rfl ?_
  refine .sync (mid := fun _ => .mutex 0) (fun _ => .inr rfl) ?_
  refine .sync (mid := fun _ => .thread 1) (fun _ => .inr rfl) ?_
  refine .cell rfl ?_
  refine .cell rfl ?_
  refine .sync (fun _ => .inl rfl) ?_
  refine .sync (fun _ => .inl rfl) ?_
  refine .sync (mid := fun _ => .result 1) (fun _ => .inr rfl) ?_
  refine .sync (mid := fun _ => .thread 0) (fun _ => .inr rfl) ?_
  refine .cell rfl ?_
  exact .sync (fun _ => .inl rfl) .nil

theorem handoff_ok : ∃ last, (scObs start).result (handoff 8) last ∧ last.heap 3 = some 9 ∧
    last.control.done := by
  let last := (start.replay? (handoff 8)).getD start
  refine ⟨last, replay_iff.mp rfl, rfl, ?_⟩
  intro t
  change (Function.update (Function.update (Function.update
    (Function.update start.control.thread 1 .running) 1 .ended) 1 .retired) 0 .retired t).live = false
  by_cases h : t = 0
  · simp [h, Thread.live]
  by_cases j : t = 1 <;> simp [h, j, start, World.initial, Control.initial, Thread.live]

theorem handoff_no_stale (last : World Nat) : ¬ fullUB start (handoff 7) last := by
  intro bad
  have eq := replay_iff.mpr ((handoff_owned 7).full_iff.mp bad)
  have no : start.replay? (handoff 7) = none := rfl
  rw [no] at eq
  contradiction

end Litmus
end Silmaril.Proofs.SSA.MemoryDialects
