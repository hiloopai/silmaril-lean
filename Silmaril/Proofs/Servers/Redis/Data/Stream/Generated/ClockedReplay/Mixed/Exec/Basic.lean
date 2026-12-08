module

public import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec.Defs
import Silmaril.Servers.Redis.Wire.Thms

/-! Proofs for the typed nonempty mixed FIFO batch replay.

The key technique mirrors `ClockedExec/Basic.lean`: build ops from a simple
recursion (`buildOps`) that matches `Legal`'s inductive structure, prove `Legal`
for those, then transfer to `batchLog`-indexed ops via `legal_ofFun_id_irrelevant`.
This avoids fighting `List.mapIdx`'s `.go` accumulator. -/

public section

namespace Silmaril.Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec

open Silmaril.Servers.Redis (Bytes Key)
open Silmaril.Servers.Redis.Data (Limits Response Store)
open Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec
open Silmaril.Servers.Redis.Data.TypedExec (batchLog atomicWith batchLog_exact)
open Silmaril.Servers.State (Legal Op Atomic)

/-! ## runSlots properties -/

theorem runSlots_length (limits : Limits) (now : UInt64) :
    ∀ (store : Store) (slots : List MixedSlot),
    (runSlots limits now store slots).1.length = slots.length
  | _, [] => rfl
  | store, slot :: rest => by
    simp only [runSlots]
    exact congrArg (· + 1) (runSlots_length limits now _ rest)

theorem mixedExecBatch_length (limits : Limits) (now : UInt64) (store : Store)
    (batch : Batch) :
    (mixedExecBatch limits now store batch).1.length = batch.length :=
  runSlots_length limits now store batch.toList

/-! ## Op-building recursion

Build ops from the same structural recursion as `runSlots`, with dummy IDs (0).
`Legal` for `Atomic.ofFun` only checks `f s req = (resp, s')` per step, ignoring
the op ID, so these ops produce a legal trace directly. -/

/-- Build ops from the runSlots recursion with dummy IDs. -/
private def buildOps (limits : Limits) (now : UInt64) (store : Store) :
    List MixedSlot → List (Op MixedSlot Response)
  | [] => []
  | slot :: rest =>
    let (reply, next) := slotStep limits now store slot
    ⟨0, slot, reply⟩ :: buildOps limits now next rest

/-- `buildOps` produces ops whose req projection is the original slots. -/
private theorem buildOps_req (limits : Limits) (now : UInt64) :
    ∀ (store : Store) (slots : List MixedSlot),
    (buildOps limits now store slots).map Op.req = slots
  | _, [] => rfl
  | store, slot :: rest => by
    simp only [buildOps, List.map_cons]
    exact congrArg (slot :: ·) (buildOps_req limits now _ rest)

/-- `buildOps` produces ops whose resp projection is `runSlots`'s replies. -/
private theorem buildOps_resp (limits : Limits) (now : UInt64) :
    ∀ (store : Store) (slots : List MixedSlot),
    (buildOps limits now store slots).map Op.resp = (runSlots limits now store slots).1
  | _, [] => rfl
  | store, slot :: rest => by
    simp only [buildOps, runSlots, List.map_cons]
    exact congrArg (_ :: ·) (buildOps_resp limits now _ rest)

/-- `Legal` holds for `buildOps` output, by structural induction matching
`Legal`'s recursive definition. -/
private theorem buildOps_legal (limits : Limits) (now : UInt64) :
    ∀ (store : Store) (slots : List MixedSlot),
    Legal (slotAtomic limits now) store (buildOps limits now store slots)
      (runSlots limits now store slots).2
  | _, [] => rfl
  | store, slot :: rest => by
    simp only [buildOps, runSlots]
    exact ⟨(slotStep limits now store slot).2, rfl, buildOps_legal limits now _ rest⟩

/-! ## Transfer helpers

`Legal` for `Atomic.ofFun f` is insensitive to op IDs: it only checks
`f s req = (resp, s')`. We replicate the two key transfer lemmas from
`ClockedExec/Basic.lean` (they are `private` there). -/

/-- Legal under `ofFun` is insensitive to operation IDs — only req and resp matter. -/
private theorem legal_ofFun_id_irrelevant {S Req Resp : Type} (f : S → Req → Resp × S)
    {s s' : S} {ops₁ ops₂ : List (Op Req Resp)}
    (h : Legal (Atomic.ofFun f) s ops₁ s')
    (hreq : ops₂.map Op.req = ops₁.map Op.req)
    (hresp : ops₂.map Op.resp = ops₁.map Op.resp) :
    Legal (Atomic.ofFun f) s ops₂ s' := by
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

/-- Determinism: two Legal runs of `Atomic.ofFun f` from the same state with the
same requests produce the same responses and final state. -/
private theorem legal_ofFun_det {S Req Resp : Type} (f : S → Req → Resp × S)
    {s : S} {ops₁ ops₂ : List (Op Req Resp)} {s₁ s₂ : S}
    (h₁ : Legal (Atomic.ofFun f) s ops₁ s₁)
    (h₂ : Legal (Atomic.ofFun f) s ops₂ s₂)
    (heq : ops₁.map Op.req = ops₂.map Op.req) :
    ops₁.map Op.resp = ops₂.map Op.resp ∧ s₁ = s₂ := by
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

/-! ## Core: Legal from runSlots (via buildOps + id-irrelevance) -/

/-- Core: `runSlots` produces a `Legal` sequential trace under `slotAtomic`.

The proof builds ops via `buildOps` (same recursion as `runSlots`, dummy IDs),
proves `Legal` for those (trivially by induction), then transfers to
`batchLog`-indexed ops via `legal_ofFun_id_irrelevant`. -/
theorem runSlots_legal (limits : Limits) (now : UInt64)
    (slots : List MixedSlot) (store₀ : Store) :
    Legal (slotAtomic limits now) store₀
      (batchLog slots (runSlots limits now store₀ slots).1)
      (runSlots limits now store₀ slots).2 := by
  have hleg := buildOps_legal limits now store₀ slots
  have hlen : slots.length = (runSlots limits now store₀ slots).1.length :=
    (runSlots_length limits now store₀ slots).symm
  have ⟨hbl_req, hbl_resp⟩ := batchLog_exact hlen
  exact legal_ofFun_id_irrelevant (slotStep limits now) hleg
    (hbl_req.trans (buildOps_req limits now store₀ slots).symm)
    (hbl_resp.trans (buildOps_resp limits now store₀ slots).symm)

/-! ## BatchResult backward: Legal → runSlots -/

/-- A `Legal` trace under `slotAtomic` determines the same execution as
`runSlots`, by determinism of the step function. -/
private theorem runSlots_det (limits : Limits) (now : UInt64)
    (slots : List MixedSlot) (store₀ : Store)
    (replies : List Response) (store₁ : Store)
    (hleg : Legal (slotAtomic limits now) store₀ (batchLog slots replies) store₁)
    (hlen : slots.length = replies.length) :
    runSlots limits now store₀ slots = (replies, store₁) := by
  -- Build a reference Legal from runSlots
  have href := runSlots_legal limits now slots store₀
  have hlen' : slots.length = (runSlots limits now store₀ slots).1.length :=
    (runSlots_length limits now store₀ slots).symm
  -- batchLog projections for the given replies
  have ⟨bl_req, _⟩ := batchLog_exact hlen
  -- batchLog projections for the runSlots replies
  have ⟨bl_req', _⟩ := batchLog_exact hlen'
  -- Both batchLog ops have the same req projection (= slots)
  have heq_req := bl_req.trans bl_req'.symm
  -- By determinism: same responses and final state
  have ⟨hresps, hfinal⟩ := legal_ofFun_det (slotStep limits now) hleg href heq_req
  -- Extract replies and store from batchLog resp projections
  have ⟨_, bl_resp⟩ := batchLog_exact hlen
  have ⟨_, bl_resp'⟩ := batchLog_exact hlen'
  have hreplies : replies = (runSlots limits now store₀ slots).1 :=
    bl_resp.symm.trans (hresps.trans bl_resp')
  rw [hreplies, hfinal]

/-! ## BatchResult iff -/

theorem mixedExecBatch_iff (limits : Limits) (now : UInt64) (store₀ : Store)
    (batch : Batch) (replies : List Response) (store₁ : Store) :
    BatchResult limits now store₀ batch replies store₁ ↔
      mixedExecBatch limits now store₀ batch = (replies, store₁) := by
  constructor
  · -- Forward: BatchResult → executable
    intro ⟨hlen, hleg⟩
    exact runSlots_det limits now batch.toList store₀ replies store₁ hleg hlen
  · -- Backward: executable → BatchResult
    intro h
    have hfst : (runSlots limits now store₀ batch.toList).1 = replies := congrArg Prod.fst h
    have hsnd : (runSlots limits now store₀ batch.toList).2 = store₁ := congrArg Prod.snd h
    constructor
    · have := runSlots_length limits now store₀ batch.toList
      rw [hfst] at this; exact this.symm
    · rw [← hfst, ← hsnd]
      exact runSlots_legal limits now batch.toList store₀

/-! ## BatchResult sound -/

theorem mixedExecBatch_sound (limits : Limits) (now : UInt64) (store₀ : Store)
    (batch : Batch) :
    let result := mixedExecBatch limits now store₀ batch
    BatchResult limits now store₀ batch result.1 result.2 :=
  ⟨(mixedExecBatch_length limits now store₀ batch).symm,
   runSlots_legal limits now batch.toList store₀⟩

/-! ## Bridge to TypedExec.atomicWith -/

theorem mixedExecBatch_atomicWith (limits : Limits) (now : UInt64) (store₀ : Store)
    (batch : Batch) :
    let result := mixedExecBatch limits now store₀ batch
    atomicWith (slotAtomic limits now) store₀
      (.exec batch.toList) (.exec result.1) result.2 :=
  ⟨(mixedExecBatch_length limits now store₀ batch).symm,
   runSlots_legal limits now batch.toList store₀⟩

/-! ## Clock-free batches -/

private theorem slotStep_clockFree {limits : Limits} {now₁ now₂ : UInt64}
    {store : Store} {slot : MixedSlot}
    (h : isClockSensitive slot = false) :
    slotStep limits now₁ store slot = slotStep limits now₂ store slot := by
  cases slot with
  | generated cmd => simp [isClockSensitive] at h
  | list request => simp [slotStep]

private theorem runSlots_clockFree (limits : Limits) (now₁ now₂ : UInt64) :
    ∀ (slots : List MixedSlot)
    (_ : ∀ slot ∈ slots, isClockSensitive slot = false)
    (store : Store),
    runSlots limits now₁ store slots = runSlots limits now₂ store slots
  | [], _, _ => rfl
  | slot :: rest, hfree, store => by
    simp only [runSlots]
    have heq := @slotStep_clockFree limits now₁ now₂ store slot (hfree slot (.head _))
    rw [heq]
    rw [runSlots_clockFree limits now₁ now₂ rest (fun s hs => hfree s (.tail _ hs))]

theorem clockFree_insensitive {limits : Limits} {now₁ now₂ : UInt64}
    {store : Store} {batch : Batch}
    (h : batchClockFree batch) :
    mixedExecBatch limits now₁ store batch = mixedExecBatch limits now₂ store batch :=
  runSlots_clockFree limits now₁ now₂ batch.toList h store

/-! ## TypedExec.atomicWith biconditional -/

/-- `TypedExec.atomicWith (slotAtomic ...) store₀ (.exec batch.toList) (.exec replies) store₁`
holds iff `mixedExecBatch` produces `(replies, store₁)`.

Since `BatchResult` unfolds to the `.exec` branch of `atomicWith`
(`fifo.length = replies.length ∧ Legal step s₀ (batchLog fifo replies) s₁`),
and `Batch.length = Batch.toList.length` by definition, the two are
definitionally equal. This is a simple corollary of `mixedExecBatch_iff`. -/
theorem atomicWith_iff_mixedExecBatch (limits : Limits) (now : UInt64)
    (store₀ : Store) (batch : Batch) (replies : List Response) (store₁ : Store) :
    atomicWith (slotAtomic limits now) store₀
      (.exec batch.toList) (.exec replies) store₁ ↔
    mixedExecBatch limits now store₀ batch = (replies, store₁) :=
  mixedExecBatch_iff limits now store₀ batch replies store₁

/-! ## Bridge to #9039 listReplay via framing witness -/

open Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed
  (listReplay listDecodeStep classifyArgv isListRequest decode_disjoint isListRequest_ofList)
open Silmaril.Servers.Redis.Wire (Frame readFrame readFrame_iff)

/-- Core: `listDecodeStep` on bytes framing a generated slot produces the same
result as `slotStep`. -/
private theorem listDecodeStep_generated {limits : Limits} {now : UInt64}
    {store : Store} {wire : Bytes} {argv : List Bytes} {rest : Bytes}
    {cmd : Silmaril.Servers.Redis.Data.Stream.Generated.Command}
    (hframe : Frame wire argv)
    (hdec : Silmaril.Servers.Redis.StreamArgv.ClockedGenerated.decode argv = some (.ok cmd)) :
    listDecodeStep limits now store (wire ++ rest) =
      some (let r := slotStep limits now store (.generated cmd); (r.1, r.2, rest)) := by
  simp only [listDecodeStep, slotStep]
  rw [show readFrame (wire ++ rest) = .ok (argv, rest) from
    (readFrame_iff (wire ++ rest) argv rest).mpr ⟨wire, hframe, rfl⟩]
  simp only [classifyArgv, hdec]

/-- Core: `listDecodeStep` on bytes framing a list slot produces the same
result as `slotStep`. -/
private theorem listDecodeStep_list {limits : Limits} {now : UInt64}
    {store : Store} {wire : Bytes} {argv : List Bytes} {rest : Bytes}
    {request : Silmaril.Servers.Redis.Data.Lists.Request}
    (hframe : Frame wire argv)
    (hdec : Silmaril.Servers.Redis.WireHistory.decode argv =
      .ok (Silmaril.Servers.Redis.WireHistory.ofList request)) :
    listDecodeStep limits now store (wire ++ rest) =
      some (let r := slotStep limits now store (.list request); (r.1, r.2, rest)) := by
  simp only [listDecodeStep, slotStep]
  rw [show readFrame (wire ++ rest) = .ok (argv, rest) from
    (readFrame_iff (wire ++ rest) argv rest).mpr ⟨wire, hframe, rfl⟩]
  simp only [classifyArgv, decode_disjoint hdec, hdec, isListRequest_ofList]

/-- When `listDecodeStep` succeeds and the recursive `listReplay` succeeds,
the composed `listReplay` at a cons schedule succeeds with the combined result.
This isolates the `do`-notation / `Option.bind` simplification. -/
private theorem listReplay_step {limits : Limits} {now : UInt64} {store : Store}
    {bytes rest : Bytes} {reply : Response} {next : Store}
    {schedule : List UInt64} {replies : List Response} {final : Store} {suffix : Bytes}
    (h1 : listDecodeStep limits now store bytes = some (reply, next, rest))
    (h2 : listReplay limits next rest schedule = some (replies, final, suffix)) :
    listReplay limits store bytes (now :: schedule) =
      some (reply :: replies, final, suffix) := by
  simp [listReplay, h1, h2, bind, Option.bind]

/-- `listReplay` with a repeated timestamp on framed bytes = `runSlots`.

By induction on `FramedSlots`, each step's `listDecodeStep` reads the
frame, classifies the argv to the same typed slot, and runs the same
step function as `slotStep`. -/
private theorem listReplay_runSlots (limits : Limits) (now : UInt64) :
    ∀ (store : Store) (slots : List MixedSlot) (bytes suffix : Bytes),
    FramedSlots bytes slots suffix →
    listReplay limits store bytes (List.replicate slots.length now) =
      some ((runSlots limits now store slots).1,
            (runSlots limits now store slots).2,
            suffix)
  | _, [], _, _, .nil _ => by simp [listReplay, runSlots]
  | store, .generated cmd :: rest, _, suffix, .generated hframe hdec hrest => by
    simp only [runSlots, List.length_cons, List.replicate]
    exact listReplay_step (listDecodeStep_generated hframe hdec)
      (listReplay_runSlots limits now _ rest _ suffix hrest)
  | store, .list request :: rest, _, suffix, .list hframe hdec hrest => by
    simp only [runSlots, List.length_cons, List.replicate]
    exact listReplay_step (listDecodeStep_list hframe hdec)
      (listReplay_runSlots limits now _ rest _ suffix hrest)

/-- Bridge: when wire bytes frame a batch's typed slots (`FramedSlots`), the
#9039 `listReplay` with `List.replicate batch.length now` returns the same
replies and final store as `mixedExecBatch`, plus the untouched suffix.

The premise `FramedSlots` is structural — it says the bytes decode to the
slots, not that replay succeeds. The proof composes per-slot agreement
(each `listDecodeStep` matches `slotStep`) over the full batch. -/
theorem listReplay_of_framed (limits : Limits) (now : UInt64) (store : Store)
    (batch : Batch) (bytes suffix : Bytes)
    (hf : FramedSlots bytes batch.toList suffix) :
    listReplay limits store bytes (List.replicate batch.length now) =
      some ((mixedExecBatch limits now store batch).1,
            (mixedExecBatch limits now store batch).2,
            suffix) :=
  listReplay_runSlots limits now store batch.toList bytes suffix hf

end Silmaril.Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec
