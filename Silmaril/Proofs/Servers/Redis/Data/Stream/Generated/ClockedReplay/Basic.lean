module

public import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Defs
import Silmaril.Proofs.Servers.Redis.Data.Stream.Generated.Basic

set_option linter.unusedSimpArgs false

public section

namespace Silmaril.Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay

open Silmaril.Servers.Redis (Key Bytes)
open Silmaril.Servers.Redis.Data
open Silmaril.Servers.Redis.Data.Stream
open Silmaril.Servers.Redis.Data.Stream.Generated
open Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay

attribute [local instance] lexOrd

private theorem ok_bind {ε α β : Type} (x : α) (f : α → Except ε β) :
    (Except.ok x >>= f) = f x := rfl

private theorem error_bind {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f) = Except.error e := rfl

/-- `autoID` agrees with `candidate … .auto`, which always succeeds. -/
theorem autoID_eq_candidate (now : UInt64) (last : ID) :
    candidate now last .auto = some (autoID now last) := by
  rfl

/-- `autoID` always produces an ID strictly above `last`, whatever `now` reads. -/
theorem autoID_advance (now : UInt64) {last : ID} (h : last ≠ ID.max) :
    compare last (autoID now last) = .lt := by
  unfold autoID
  split
  · exact (Silmaril.Proofs.Servers.Redis.Data.Stream.Generated.compare_lt_iff _ _).mpr
      (.inl ‹_›)
  · exact Silmaril.Proofs.Servers.Redis.Data.Stream.Generated.succ_advance h

/-- The derived auto ID is never `0-0`. -/
theorem autoID_nonzero (now : UInt64) {last : ID} (h : last ≠ ID.max) :
    autoID now last ≠ ID.min := by
  intro hmz
  have adv := autoID_advance now h
  rw [hmz] at adv
  exact absurd ((Silmaril.Proofs.Servers.Redis.Data.Stream.Generated.compare_lt_iff
    last ID.min).mp adv) (by simp [ID.min, UInt64.lt_iff_toNat_lt])

/-- When the clock contributes (`last.ms < now`), the derived ID is `(now, 0)`. -/
theorem autoID_clock (now : UInt64) (last : ID) (h : clockContributes now last) :
    autoID now last = ⟨now, 0⟩ := by
  unfold autoID clockContributes at *; simp [h]

/-- When the clock does not contribute (`now ≤ last.ms`), the derived ID is `ID.succ last`. -/
theorem autoID_succ (now : UInt64) (last : ID) (h : ¬clockContributes now last) :
    autoID now last = ID.succ last := by
  unfold autoID clockContributes at *; simp [h]

/-- `autoStep` equals the generated step at the same time, key and arguments. -/
theorem autoStep_eq (now : UInt64) (store : Store) (key : Key) (fieldValue : Bytes × Bytes)
    (more : List (Bytes × Bytes)) (noMkstream : Bool) :
    autoStep now store key fieldValue more noMkstream =
      Generated.step now store (.xadd key .auto fieldValue more noMkstream) := by
  rfl

/-- Two different command-time snapshots produce the same step result when neither
contributes (both are behind or equal to `last.ms`): the successor rule dominates. -/
theorem auto_time_insensitive_behind {now₁ now₂ : UInt64} {store : Store} {key : Key}
    {fieldValue : Bytes × Bytes} {more : List (Bytes × Bytes)} {noMkstream : Bool}
    (h₁ : ¬clockContributes now₁ (lastGenerated store key))
    (h₂ : ¬clockContributes now₂ (lastGenerated store key)) :
    autoStep now₁ store key fieldValue more noMkstream =
      autoStep now₂ store key fieldValue more noMkstream := by
  unfold clockContributes at h₁ h₂
  -- Suffices to show execute gives the same result
  suffices he : Generated.execute now₁ store (.xadd key .auto fieldValue more noMkstream) =
      Generated.execute now₂ store (.xadd key .auto fieldValue more noMkstream) by
    simp only [autoStep, Generated.step, he]
  -- Case-split on the key lookup to resolve getStream and relate lastGenerated
  simp only [Generated.execute, getStream]
  cases hk : store key with
  | none =>
    -- Missing key: getStream = .ok none, lastGenerated = ID.min
    simp only [lastGenerated, hk] at h₁ h₂
    simp only [hk, ok_bind, candidate, Value.empty, Option.getD_none, h₁, h₂, ite_false]
  | some val =>
    cases val with
    | stream value =>
      -- Existing stream: getStream = .ok (some value)
      simp only [lastGenerated, hk] at h₁ h₂
      simp only [hk, ok_bind, candidate, Option.getD_some, h₁, h₂, ite_false]
    | _ =>
      -- Wrong type: getStream = .error .wrongType, same error on both sides
      simp only [hk, error_bind]

/-- The milliseconds step (with an explicit ms, not `*`) is unaffected by the command time:
it projects through `autoStep`'s layer unchanged. -/
theorem milliseconds_time_projection (now₁ now₂ : UInt64) (store : Store) (key : Key)
    (ms : UInt64) (fieldValue : Bytes × Bytes) (more : List (Bytes × Bytes))
    (noMkstream : Bool) :
    Generated.step now₁ store (.xadd key (.milliseconds ms) fieldValue more noMkstream) =
      Generated.step now₂ store (.xadd key (.milliseconds ms) fieldValue more noMkstream) := by
  rfl

/-! ## Trace replay proofs -/

private theorem schedule_go_snd :
    ∀ (n : Nat) (trace : SnapshotTrace),
    (SnapshotTrace.schedule.go n trace).map Prod.snd = trace
  | _, [] => rfl
  | n, x :: xs => congrArg (x :: ·) (schedule_go_snd (n + 1) xs)

/-- The schedule preserves the original trace as the second components. -/
theorem schedule_snd (trace : SnapshotTrace) : trace.schedule.map Prod.snd = trace :=
  schedule_go_snd 0 trace

/-- `runSchedule` produces a legal sequential run under `Atomic.ofFun`. -/
private theorem runSchedule_legal {S Req Resp : Type} (handle : S → Req → Resp × S) :
    ∀ (store : S) (sched : List (Nat × Req)),
    Silmaril.Servers.State.Legal (Silmaril.Servers.State.Atomic.ofFun handle) store
      (Silmaril.Servers.Redis.runSchedule handle store sched).1
      (Silmaril.Servers.Redis.runSchedule handle store sched).2
  | _, [] => rfl
  | store, (_, cmd) :: rest =>
    ⟨(handle store cmd).2, rfl, runSchedule_legal handle (handle store cmd).2 rest⟩

/-- The requests in the operations produced by `runSchedule` match the schedule's commands. -/
private theorem runSchedule_req {S Req Resp : Type} (handle : S → Req → Resp × S) :
    ∀ (store : S) (sched : List (Nat × Req)),
    (Silmaril.Servers.Redis.runSchedule handle store sched).1.map
      Silmaril.Servers.State.Op.req = sched.map Prod.snd
  | _, [] => rfl
  | store, (_, cmd) :: rest =>
    congrArg (cmd :: ·) (runSchedule_req handle (handle store cmd).2 rest)

/-- The executable replay satisfies its relational specification: the operations form a
legal sequential run of `timedStep` from the initial store, and their requests match
the trace in order. -/
theorem replayTrace_sound (store₀ : Store) (trace : SnapshotTrace) :
    TraceResult store₀ trace (replayTrace store₀ trace).1 (replayTrace store₀ trace).2 :=
  ⟨runSchedule_legal Generated.timedStep store₀ trace.schedule,
   (runSchedule_req Generated.timedStep store₀ trace.schedule).trans (schedule_snd trace)⟩

/-- A legal sequential run of `Atomic.ofFun f` with matching requests uniquely
determines the responses and final state. -/
private theorem legal_ofFun_deterministic {S Req Resp : Type} (f : S → Req → Resp × S)
    {s : S} {ops₁ ops₂ : List (Silmaril.Servers.State.Op Req Resp)} {s₁ s₂ : S}
    (h₁ : Silmaril.Servers.State.Legal (Silmaril.Servers.State.Atomic.ofFun f) s ops₁ s₁)
    (h₂ : Silmaril.Servers.State.Legal (Silmaril.Servers.State.Atomic.ofFun f) s ops₂ s₂)
    (heq : ops₁.map Silmaril.Servers.State.Op.req = ops₂.map Silmaril.Servers.State.Op.req) :
    ops₁.map Silmaril.Servers.State.Op.resp = ops₂.map Silmaril.Servers.State.Op.resp ∧ s₁ = s₂ := by
  induction ops₁ generalizing ops₂ s with
  | nil =>
    cases ops₂ with
    | nil => exact ⟨rfl, h₁.symm.trans h₂⟩
    | cons _ _ => simp [List.map_cons] at heq
  | cons o₁ rest₁ ih =>
    cases ops₂ with
    | nil => simp [List.map_cons] at heq
    | cons o₂ rest₂ =>
      simp only [List.map_cons, List.cons.injEq] at heq ⊢
      obtain ⟨hreq, hrest⟩ := heq
      obtain ⟨s₁', h₁a, h₁b⟩ := h₁
      obtain ⟨s₂', h₂a, h₂b⟩ := h₂
      rw [hreq] at h₁a
      have hpair := h₁a.symm.trans h₂a
      have hresp : o₁.resp = o₂.resp := congrArg Prod.fst hpair
      have hs' : s₁' = s₂' := congrArg Prod.snd hpair
      rw [hs'] at h₁b
      exact ⟨⟨hresp, (ih h₁b h₂b hrest).1⟩, (ih h₁b h₂b hrest).2⟩

/-- The relational trace result holds for given responses and final store if and only if
they equal those of the executable `replayTrace`. Since `timedStep` is a total function,
the relational `Legal` characterization uniquely determines the responses and final store.

This is the iff between the relational specification (`TraceResult`, using `State.Legal`
and `State.Atomic.ofFun`) and the executable replay (`replayResponses`, `replayTrace`).
The schedule is fixed and externally supplied; this theorem does not claim anything about
concurrent or reordered schedules. -/
theorem replayTrace_iff (store₀ : Store) (trace : SnapshotTrace)
    (resps : List Response) (store₁ : Store) :
    (∃ ops, TraceResult store₀ trace ops store₁ ∧
      ops.map Silmaril.Servers.State.Op.resp = resps) ↔
    replayResponses store₀ trace = resps ∧ (replayTrace store₀ trace).2 = store₁ := by
  constructor
  · rintro ⟨ops, ⟨hleg, hreq⟩, hresp⟩
    have sound := replayTrace_sound store₀ trace
    have det := legal_ofFun_deterministic Generated.timedStep
      hleg sound.1 (hreq.trans sound.2.symm)
    exact ⟨det.1.symm.trans hresp, det.2.symm⟩
  · rintro ⟨hresp, hstore⟩
    refine ⟨(replayTrace store₀ trace).1, ?_, hresp⟩
    rw [← hstore]
    exact replayTrace_sound store₀ trace

/-! ## Time erasure -/

/-- A clock-insensitive command produces the same step result regardless of its timestamp.
This is the per-step time-erasure projection: for `<ms>-*` and all explicit-ID stream
commands, the `commandTimeSnapshot()` value is irrelevant. -/
theorem clockInsensitive_step (store : Store) (tc : UInt64 × Generated.Command)
    (h : isClockInsensitive tc.2 = true) :
    Generated.timedStep store tc = Generated.timedStep store (eraseTime tc) := by
  obtain ⟨now, cmd⟩ := tc
  cases cmd with
  | xadd key spec fv more nomk =>
    cases spec with
    | auto => simp [isClockInsensitive] at h
    | milliseconds ms => rfl
  | explicit cmd => rfl

/-- Auxiliary: `runSchedule timedStep` over a schedule and its time-erased counterpart
produce the same responses and final store when every command is clock-insensitive. -/
private theorem runSchedule_eraseTime_aux :
    ∀ (n : Nat) (store : Store) (trace : SnapshotTrace)
      (_ : ∀ tc ∈ trace, isClockInsensitive tc.2 = true),
    let sched := SnapshotTrace.schedule.go n trace
    let esched := SnapshotTrace.schedule.go n (trace.map eraseTime)
    (Silmaril.Servers.Redis.runSchedule Generated.timedStep store sched).1.map
        Silmaril.Servers.State.Op.resp =
      (Silmaril.Servers.Redis.runSchedule Generated.timedStep store esched).1.map
        Silmaril.Servers.State.Op.resp ∧
    (Silmaril.Servers.Redis.runSchedule Generated.timedStep store sched).2 =
      (Silmaril.Servers.Redis.runSchedule Generated.timedStep store esched).2
  | _, _, [], _ => ⟨rfl, rfl⟩
  | n, store, tc :: rest, h => by
    have htc : isClockInsensitive tc.2 = true := h tc (.head rest)
    have hrest : ∀ tc' ∈ rest, isClockInsensitive tc'.2 = true :=
      fun tc' hmem => h tc' (.tail tc hmem)
    simp only [SnapshotTrace.schedule.go, List.map_cons,
      Silmaril.Servers.Redis.runSchedule, List.map_cons]
    rw [clockInsensitive_step store tc htc]
    have ih := runSchedule_eraseTime_aux (n + 1)
      (Generated.timedStep store (eraseTime tc)).2 rest hrest
    exact ⟨congrArg _ ih.1, ih.2⟩

/-- If every command in a trace is clock-insensitive, then erasing all timestamps
produces the same replay responses and the same final store. The proof proceeds by
induction over the trace, applying `clockInsensitive_step` at each position. -/
theorem clockInsensitive_trace (store : Store) (trace : SnapshotTrace)
    (h : ∀ tc ∈ trace, isClockInsensitive tc.2 = true) :
    replayResponses store trace = replayResponses store (trace.map eraseTime) ∧
    (replayTrace store trace).2 = (replayTrace store (trace.map eraseTime)).2 :=
  runSchedule_eraseTime_aux 0 store trace h

end Silmaril.Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay
