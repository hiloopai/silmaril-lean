module

public import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec.Defs
import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Thms
import Silmaril.Servers.Redis.Data.TypedExec.Thms

set_option linter.unusedSimpArgs false

public section

namespace Silmaril.Proofs.Servers.Redis.Data.Stream.Generated.ClockedExec

open Silmaril.Servers.Redis (Key Bytes)
open Silmaril.Servers.Redis.Data
open Silmaril.Servers.Redis.Data.Stream
open Silmaril.Servers.Redis.Data.Stream.Generated
open Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay
open Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec

/-! ## Core iff: executable batch = relational specification -/

/-- The executable batch replay satisfies its relational specification. -/
theorem execBatch_sound (now : UInt64) (store₀ : Store) (batch : Batch) :
    BatchResult now store₀ batch (execBatchFull now store₀ batch).1
      (execBatchFull now store₀ batch).2 :=
  ClockedReplay.replayTrace_sound store₀ (sharedTrace now batch)

/-- The relational batch result holds for given responses and final store if and
only if they equal those of the executable `execBatch`. -/
theorem execBatch_iff (now : UInt64) (store₀ : Store) (batch : Batch)
    (replies : List Response) (store₁ : Store) :
    ExecResult now store₀ batch replies store₁ ↔
    execResponses now store₀ batch = replies ∧
      (execBatch now store₀ batch).2 = store₁ := by
  change (∃ ops, TraceResult store₀ (sharedTrace now batch) ops store₁ ∧
    ops.map Silmaril.Servers.State.Op.resp = replies) ↔ _
  rw [ClockedReplay.replayTrace_iff]
  constructor
  · rintro ⟨hresp, hstore⟩
    exact ⟨hresp, hstore⟩
  · rintro ⟨hresp, hstore⟩
    exact ⟨hresp, hstore⟩

/-- The response list has the same length as the batch. -/
theorem execResponses_length (now : UInt64) (store : Store) (batch : Batch) :
    (execResponses now store batch).length = batch.length := by
  unfold execResponses execBatch
  simp only [List.length_map]
  have sound := ClockedReplay.replayTrace_sound store (sharedTrace now batch)
  have hreq := sound.2
  have hlen : (replayTrace store (sharedTrace now batch)).1.length =
      (sharedTrace now batch).length := by
    rw [← List.length_map (f := Silmaril.Servers.State.Op.req), hreq]
  rw [hlen, sharedTrace_length]

/-! ## Erased shared traces are equal -/

private theorem erased_sharedTrace_eq (now₁ now₂ : UInt64) (batch : Batch) :
    (sharedTrace now₁ batch).map eraseTime = (sharedTrace now₂ batch).map eraseTime := by
  simp [sharedTrace, eraseTime, List.map_map, Function.comp_def]

/-! ## Clock erasure for insensitive batches -/

/-- If every command in a batch is clock-insensitive, then any two shared
snapshots produce the same responses and the same final store. -/
theorem clockInsensitive_batch {now₁ now₂ : UInt64} {store : Store} {batch : Batch}
    (h : batchClockInsensitive batch) :
    execBatch now₁ store batch = execBatch now₂ store batch := by
  unfold execBatch
  have h₁ : ∀ tc ∈ sharedTrace now₁ batch, isClockInsensitive tc.2 = true := by
    intro tc hmem; simp [sharedTrace] at hmem
    obtain ⟨cmd, hcmd, rfl⟩ := hmem; exact h cmd hcmd
  have h₂ : ∀ tc ∈ sharedTrace now₂ batch, isClockInsensitive tc.2 = true := by
    intro tc hmem; simp [sharedTrace] at hmem
    obtain ⟨cmd, hcmd, rfl⟩ := hmem; exact h cmd hcmd
  have e₁ := ClockedReplay.clockInsensitive_trace store (sharedTrace now₁ batch) h₁
  have e₂ := ClockedReplay.clockInsensitive_trace store (sharedTrace now₂ batch) h₂
  have hse := erased_sharedTrace_eq now₁ now₂ batch
  have hresp : replayResponses store (sharedTrace now₁ batch) =
      replayResponses store (sharedTrace now₂ batch) :=
    e₁.1.trans (hse ▸ e₂.1.symm)
  have hstore : (replayTrace store (sharedTrace now₁ batch)).2 =
      (replayTrace store (sharedTrace now₂ batch)).2 :=
    e₁.2.trans (hse ▸ e₂.2.symm)
  show (let trace := sharedTrace now₁ batch
        let r := ClockedReplay.replayTrace store trace
        (r.1.map Silmaril.Servers.State.Op.resp, r.2)) =
       (let trace := sharedTrace now₂ batch
        let r := ClockedReplay.replayTrace store trace
        (r.1.map Silmaril.Servers.State.Op.resp, r.2))
  exact Prod.ext hresp hstore

/-! ## Bridge to TypedExec.atomicWith -/

/-- Local schedule: index a list of commands starting at `n`. -/
private def indexCmds (n : Nat) : List Generated.Command → List (Nat × Generated.Command)
  | [] => []
  | cmd :: cmds => (n, cmd) :: indexCmds (n + 1) cmds

private theorem indexCmds_snd :
    ∀ (n : Nat) (cmds : List Generated.Command),
    (indexCmds n cmds).map Prod.snd = cmds
  | _, [] => rfl
  | n, _ :: cmds => congrArg _ (indexCmds_snd (n + 1) cmds)

/-- `runSchedule` with a deterministic handler produces a legal sequential run. -/
private theorem runSchedule_legal_gen {S Req Resp : Type} (handle : S → Req → Resp × S) :
    ∀ (store : S) (sched : List (Nat × Req)),
    Silmaril.Servers.State.Legal (Silmaril.Servers.State.Atomic.ofFun handle) store
      (Silmaril.Servers.Redis.runSchedule handle store sched).1
      (Silmaril.Servers.Redis.runSchedule handle store sched).2
  | _, [] => rfl
  | store, (_, cmd) :: rest =>
    ⟨(handle store cmd).2, rfl, runSchedule_legal_gen handle (handle store cmd).2 rest⟩

/-- The requests in `runSchedule` output match the schedule's commands. -/
private theorem runSchedule_req_gen {S Req Resp : Type} (handle : S → Req → Resp × S) :
    ∀ (store : S) (sched : List (Nat × Req)),
    (Silmaril.Servers.Redis.runSchedule handle store sched).1.map
      Silmaril.Servers.State.Op.req = sched.map Prod.snd
  | _, [] => rfl
  | store, (_, cmd) :: rest =>
    congrArg (cmd :: ·) (runSchedule_req_gen handle (handle store cmd).2 rest)

/-- A legal sequential run of `Atomic.ofFun f` with matching requests uniquely determines
the responses and final state. -/
private theorem legal_ofFun_det {S Req Resp : Type} (f : S → Req → Resp × S)
    {s : S} {ops₁ ops₂ : List (Silmaril.Servers.State.Op Req Resp)} {s₁ s₂ : S}
    (h₁ : Silmaril.Servers.State.Legal (Silmaril.Servers.State.Atomic.ofFun f) s ops₁ s₁)
    (h₂ : Silmaril.Servers.State.Legal (Silmaril.Servers.State.Atomic.ofFun f) s ops₂ s₂)
    (heq : ops₁.map Silmaril.Servers.State.Op.req = ops₂.map Silmaril.Servers.State.Op.req) :
    ops₁.map Silmaril.Servers.State.Op.resp = ops₂.map Silmaril.Servers.State.Op.resp ∧
      s₁ = s₂ := by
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

/-- Legal under `ofFun` is insensitive to operation IDs — only requests and responses matter. -/
private theorem legal_ofFun_id_irrelevant {S Req Resp : Type} (f : S → Req → Resp × S)
    {s s' : S} {ops₁ ops₂ : List (Silmaril.Servers.State.Op Req Resp)}
    (h : Silmaril.Servers.State.Legal (Silmaril.Servers.State.Atomic.ofFun f) s ops₁ s')
    (hreq : ops₂.map Silmaril.Servers.State.Op.req = ops₁.map Silmaril.Servers.State.Op.req)
    (hresp : ops₂.map Silmaril.Servers.State.Op.resp = ops₁.map Silmaril.Servers.State.Op.resp) :
    Silmaril.Servers.State.Legal (Silmaril.Servers.State.Atomic.ofFun f) s ops₂ s' := by
  induction ops₁ generalizing ops₂ s with
  | nil =>
    cases ops₂ with
    | nil => exact h
    | cons _ _ => simp at hreq
  | cons o₁ rest₁ ih =>
    cases ops₂ with
    | nil => simp at hreq
    | cons o₂ rest₂ =>
      simp only [List.map_cons, List.cons.injEq] at hreq hresp
      obtain ⟨s₁, h₁, hrest⟩ := h
      exact ⟨s₁, hreq.1 ▸ hresp.1 ▸ h₁, ih hrest hreq.2 hresp.2⟩

/-- Threading `slotStep now` through commands produces the same responses and final store
as threading `Generated.timedStep` through the shared trace. The two handlers agree at every
step because `slotStep now s cmd = timedStep s (now, cmd)` definitionally. -/
private theorem slot_resp_eq_timed (now : UInt64) :
    ∀ (cmds : List Generated.Command) (s : Store) (n : Nat),
    (Silmaril.Servers.Redis.runSchedule (slotStep now) s (indexCmds n cmds)).1.map
      Silmaril.Servers.State.Op.resp =
    (Silmaril.Servers.Redis.runSchedule Generated.timedStep s
      (SnapshotTrace.schedule.go n (cmds.map (now, ·)))).1.map
      Silmaril.Servers.State.Op.resp ∧
    (Silmaril.Servers.Redis.runSchedule (slotStep now) s (indexCmds n cmds)).2 =
    (Silmaril.Servers.Redis.runSchedule Generated.timedStep s
      (SnapshotTrace.schedule.go n (cmds.map (now, ·)))).2
  | [], _, _ => ⟨rfl, rfl⟩
  | cmd :: cmds, s, n => by
    simp only [indexCmds, List.map_cons, SnapshotTrace.schedule.go,
      Silmaril.Servers.Redis.runSchedule, List.map_cons]
    have ih := slot_resp_eq_timed now cmds (slotStep now s cmd).2 (n + 1)
    exact ⟨by congr 1; exact ih.1, ih.2⟩

/-- `ExecResult` is equivalent to `TypedExec.atomicWith (Atomic.ofFun (slotStep now))`:
the FIFO is a single outer-step atomic EXEC with no intervening commands.

This bridges the shared-snapshot replay (`ExecResult`, which composes
`ClockedReplay.TraceResult` with the uniform `sharedTrace`) to the outer EXEC
characterization (`TypedExec.atomicWith`, which wraps `State.Legal` on
`TypedExec.batchLog`). The connection goes through the executable `execBatch`,
which both sides uniquely determine by determinism of the step functions. -/
theorem execResult_iff_atomicWith (now : UInt64) (s : Store) (batch : Batch)
    (replies : List Response) (s' : Store) :
    ExecResult now s batch replies s' ↔
      TypedExec.atomicWith (Silmaril.Servers.State.Atomic.ofFun (slotStep now)) s
        (.exec batch.toList) (.exec replies) s' := by
  rw [execBatch_iff]
  -- LHS: execResponses now s batch = replies ∧ (execBatch now s batch).2 = s'
  -- RHS: batch.toList.length = replies.length ∧
  --      Legal (ofFun (slotStep now)) s (batchLog batch.toList replies) s'
  constructor
  · -- Forward: executable → atomicWith
    rintro ⟨hresp, hstore⟩
    subst hresp; subst hstore
    refine ⟨(execResponses_length now s batch).symm, ?_⟩
    -- Build Legal from runSchedule (slotStep now) via id-irrelevance
    have hleg := runSchedule_legal_gen (slotStep now) s (indexCmds 0 batch.toList)
    have hreqs : (Silmaril.Servers.Redis.runSchedule (slotStep now) s
        (indexCmds 0 batch.toList)).1.map Silmaril.Servers.State.Op.req = batch.toList :=
      (runSchedule_req_gen (slotStep now) s (indexCmds 0 batch.toList)).trans
        (indexCmds_snd 0 batch.toList)
    -- Relate slot replay to exec replay
    have ⟨hr, hs⟩ := slot_resp_eq_timed now batch.toList s 0
    -- execResponses definitionally equals the timed replay responses
    -- hr : slotOps.map resp = timedOps.map resp (= execResponses)
    -- hs : slotFinal = timedFinal (= (execBatch ...).2)
    -- Rewrite the goal to use slotOps
    show Silmaril.Servers.State.Legal _ s
      (TypedExec.batchLog batch.toList (execResponses now s batch))
      (execBatch now s batch).2
    rw [show execResponses now s batch =
      (Silmaril.Servers.Redis.runSchedule (slotStep now) s
        (indexCmds 0 batch.toList)).1.map Silmaril.Servers.State.Op.resp from hr.symm]
    rw [show (execBatch now s batch).2 =
      (Silmaril.Servers.Redis.runSchedule (slotStep now) s
        (indexCmds 0 batch.toList)).2 from hs.symm]
    -- batchLog has same req/resp as slotOps → transfer via id-irrelevance
    have hlen' : batch.toList.length =
      ((Silmaril.Servers.Redis.runSchedule (slotStep now) s
        (indexCmds 0 batch.toList)).1.map Silmaril.Servers.State.Op.resp).length := by
      rw [List.length_map, ← List.length_map (f := Silmaril.Servers.State.Op.req), hreqs]
    have ⟨blReq, blResp⟩ := TypedExec.batchLog_exact hlen'
    exact legal_ofFun_id_irrelevant (slotStep now) hleg (blReq.trans hreqs.symm) blResp
  · -- Backward: atomicWith → executable (by determinism)
    rintro ⟨hlen, hleg⟩
    -- Get a reference Legal from runSchedule (slotStep now)
    have href := runSchedule_legal_gen (slotStep now) s (indexCmds 0 batch.toList)
    have hreqs_ref : (Silmaril.Servers.Redis.runSchedule (slotStep now) s
        (indexCmds 0 batch.toList)).1.map Silmaril.Servers.State.Op.req = batch.toList :=
      (runSchedule_req_gen (slotStep now) s (indexCmds 0 batch.toList)).trans
        (indexCmds_snd 0 batch.toList)
    have ⟨blReq, blResp⟩ := TypedExec.batchLog_exact hlen
    -- Both have same requests
    have heq_req := blReq.trans hreqs_ref.symm
    -- By determinism: same responses and final state
    have ⟨hresps, hfinal⟩ := legal_ofFun_det (slotStep now) hleg href heq_req
    -- Extract replies from batchLog
    have : replies = (Silmaril.Servers.Redis.runSchedule (slotStep now) s
        (indexCmds 0 batch.toList)).1.map Silmaril.Servers.State.Op.resp :=
      blResp.symm.trans hresps
    -- Relate to execBatch via slot/timed correspondence
    have ⟨hr, hs⟩ := slot_resp_eq_timed now batch.toList s 0
    exact ⟨hr.symm.trans this.symm, hs.symm.trans hfinal.symm⟩

/-! ## General origin corollary -/

/-- For any legal replay ops from a `BatchResult`, the origin index at position `i`
recovers the queued command `batch.toList[i]?`.

This is the general version of the concrete origin-indexing checks in `Checks.lean`:
it derives from the `TraceResult` hypothesis that `ops.map req = sharedTrace now batch`,
without requiring relational op IDs (which `TraceResult` leaves arbitrary). -/
theorem originIndex_eq (now : UInt64) (store₀ store₁ : Store) (batch : Batch)
    (ops : List (Silmaril.Servers.State.Op (UInt64 × Generated.Command) Response))
    (h : BatchResult now store₀ batch ops store₁) (i : Nat) :
    originIndex ops i = batch.toList[i]? := by
  unfold originIndex
  -- h.2 : ops.map Op.req = sharedTrace now batch = batch.toList.map (now, ·)
  have hreq := h.2
  -- (ops.map req)[i]? = ops[i]?.map req  (List.getElem?_map)
  -- sharedTrace = batch.toList.map (now, ·)
  -- (batch.toList.map (now, ·))[i]? = batch.toList[i]?.map (now, ·)  (List.getElem?_map)
  have h1 : ops[i]?.map Silmaril.Servers.State.Op.req = batch.toList[i]?.map (now, ·) := by
    rw [← List.getElem?_map, hreq, sharedTrace, List.getElem?_map]
  -- originIndex = ops[i]?.map (·.req.2) = (ops[i]?.map req).map Prod.snd
  --            = (batch.toList[i]?.map (now, ·)).map Prod.snd = batch.toList[i]?
  show ops[i]?.map (·.req.2) = batch.toList[i]?
  rw [show (fun o : Silmaril.Servers.State.Op _ _ => o.req.2) =
    Prod.snd ∘ Silmaril.Servers.State.Op.req from rfl,
    ← Option.map_map, h1, Option.map_map]
  simp [Function.comp_def]

end Silmaril.Proofs.Servers.Redis.Data.Stream.Generated.ClockedExec
