module

public import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec.Wire.Defs
import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec.Wire.Thms
import Silmaril.Servers.Redis.Wire.Thms

/-! Proofs for the mixed EXEC wire replay: clean MULTI/EXEC with XADD + list.

The key technique is compositional: the slot log decoder (`decodeMixedLog`) is
connected to `FramedSlots` (#9710) via a bidirectional proof, then composed with
the existing `readMulti_iff` / `readExec_iff` from `ClockedExec.Wire` for the
control frames, and `mixedExecBatch_iff` from #9710 for the batch execution. -/

set_option linter.unusedSimpArgs false

public section

namespace Silmaril.Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec.Wire

open Silmaril.Servers.Redis (Bytes)
open Silmaril.Servers.Redis.Data (Limits Response Store)
open Silmaril.Servers.Redis.Data.Stream.Generated
open Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec
open Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec.Wire
open Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed
  (classifyArgv Classified isListRequest decode_disjoint isListRequest_ofList)
open Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec.Wire
  (readMulti readExec readMulti_iff readExec_iff MultiFrame ExecFrame)
open Silmaril.Servers.Redis.Wire (Frame readFrame readFrame_iff)

/-! ## decodeMixedFrame backward helpers

These mirror `listDecodeStep_generated` and `listDecodeStep_list` from
`Proofs.…Mixed.Exec.Basic`, but return the decoded slot instead of a step
result. -/

/-- Given a generated XADD wire frame, `decodeMixedFrame` decodes it to
`.generated cmd`. -/
private theorem decodeMixedFrame_of_generated {wire rest : Bytes} {argv : List Bytes}
    {cmd : Silmaril.Servers.Redis.Data.Stream.Generated.Command}
    (hframe : Frame wire argv)
    (hdec : Silmaril.Servers.Redis.StreamArgv.ClockedGenerated.decode argv = some (.ok cmd)) :
    decodeMixedFrame (wire ++ rest) = some (.generated cmd, rest) := by
  simp only [decodeMixedFrame]
  rw [show readFrame (wire ++ rest) = .ok (argv, rest) from
    (readFrame_iff (wire ++ rest) argv rest).mpr ⟨wire, hframe, rfl⟩]
  simp only [classifyArgv, hdec]

/-- Given a list command wire frame, `decodeMixedFrame` decodes it to
`.list request`. Uses `decode_disjoint` to rule out the XADD decoder and
`isListRequest_ofList` to extract the list request. -/
private theorem decodeMixedFrame_of_list {wire rest : Bytes} {argv : List Bytes}
    {request : Silmaril.Servers.Redis.Data.Lists.Request}
    (hframe : Frame wire argv)
    (hdec : Silmaril.Servers.Redis.WireHistory.decode argv =
      .ok (Silmaril.Servers.Redis.WireHistory.ofList request)) :
    decodeMixedFrame (wire ++ rest) = some (.list request, rest) := by
  simp only [decodeMixedFrame]
  rw [show readFrame (wire ++ rest) = .ok (argv, rest) from
    (readFrame_iff (wire ++ rest) argv rest).mpr ⟨wire, hframe, rfl⟩]
  simp only [classifyArgv, decode_disjoint hdec, hdec, isListRequest_ofList]

/-! ## decodeMixedLog cons lemma -/

/-- When `decodeMixedFrame` and the recursive `decodeMixedLog` both succeed,
the composed `decodeMixedLog` at a successor count succeeds with the combined
result. -/
private theorem decodeMixedLog_cons {bytes rest : Bytes} {slot : MixedSlot}
    {n : Nat} {slots : List MixedSlot} {suffix : Bytes}
    (hdf : decodeMixedFrame bytes = some (slot, rest))
    (hlog : decodeMixedLog rest n = some (slots, suffix)) :
    decodeMixedLog bytes (n + 1) = some (slot :: slots, suffix) := by
  simp [decodeMixedLog, hdf, hlog, bind, Option.bind]

/-! ## decodeMixedLog backward: FramedSlots → executable -/

/-- `FramedSlots` implies `decodeMixedLog` succeeds with the same slots and
suffix. The count is the list length.

By induction on `FramedSlots`, each constructor provides the wire frame and
classification that `decodeMixedFrame` requires. -/
private theorem framedSlots_decodeMixedLog :
    ∀ {bytes : Bytes} {slots : List MixedSlot} {suffix : Bytes},
    FramedSlots bytes slots suffix →
    decodeMixedLog bytes slots.length = some (slots, suffix)
  | _, _, _, .nil _ => by simp [decodeMixedLog]
  | _, _, _, .generated hframe hdec hrest => by
    simp only [List.length_cons]
    exact decodeMixedLog_cons
      (decodeMixedFrame_of_generated hframe hdec)
      (framedSlots_decodeMixedLog hrest)
  | _, _, _, .list hframe hdec hrest => by
    simp only [List.length_cons]
    exact decodeMixedLog_cons
      (decodeMixedFrame_of_list hframe hdec)
      (framedSlots_decodeMixedLog hrest)

/-! ## classifyArgv extraction helpers -/

/-- If `classifyArgv` returns `.generated cmd`, then `ClockedGenerated.decode`
returned `some (.ok cmd)`. -/
private theorem decode_of_classifyArgv_generated {argv : List Bytes}
    {cmd : Silmaril.Servers.Redis.Data.Stream.Generated.Command}
    (h : classifyArgv argv = some (.generated cmd)) :
    Silmaril.Servers.Redis.StreamArgv.ClockedGenerated.decode argv = some (.ok cmd) := by
  simp only [classifyArgv] at h
  split at h
  · simp_all
  · simp at h
  · split at h <;> simp at h

/-- If `classifyArgv` returns `.legacy request`, then `WireHistory.decode`
returned `.ok request`. -/
private theorem decode_of_classifyArgv_legacy {argv : List Bytes}
    {request : Silmaril.Servers.Redis.WireHistory.Request}
    (h : classifyArgv argv = some (.legacy request)) :
    Silmaril.Servers.Redis.WireHistory.decode argv = .ok request := by
  simp only [classifyArgv] at h
  split at h
  · simp at h
  · simp at h
  · split at h
    · simp_all
    · simp at h

/-! ## decodeMixedFrame forward helpers -/

/-- When `decodeMixedFrame` decodes a generated slot, there exists a wire frame
with matching `ClockedGenerated.decode`. -/
private theorem decodeMixedFrame_generated_inv {bytes rest : Bytes}
    {cmd : Silmaril.Servers.Redis.Data.Stream.Generated.Command}
    (h : decodeMixedFrame bytes = some (.generated cmd, rest)) :
    ∃ (wire : Bytes) (argv : List Bytes), Frame wire argv ∧ bytes = wire ++ rest ∧
      Silmaril.Servers.Redis.StreamArgv.ClockedGenerated.decode argv = some (.ok cmd) := by
  unfold decodeMixedFrame at h
  match hrf : readFrame bytes with
  | .error _ => simp [hrf] at h
  | .ok (argv, rest') =>
    simp only [hrf] at h
    match hcl : classifyArgv argv with
    | none => simp [hcl] at h
    | some (.generated cmd') =>
      simp [hcl] at h
      -- h : cmd' = cmd ∧ rest' = rest; obtain ⟨rfl, rfl⟩ eliminates cmd and rest
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨wire, hframe, hbytes⟩ := (readFrame_iff bytes argv rest').mp hrf
      exact ⟨wire, argv, hframe, hbytes, decode_of_classifyArgv_generated hcl⟩
    | some (.legacy request) =>
      simp [hcl] at h
      match hir : isListRequest request with
      | none => simp [hir] at h
      | some _ => simp [hir] at h

/-- When `decodeMixedFrame` decodes a list slot, there exists a wire frame
with matching `WireHistory.decode` as `WireHistory.ofList`. -/
private theorem decodeMixedFrame_list_inv {bytes rest : Bytes}
    {req : Silmaril.Servers.Redis.Data.Lists.Request}
    (h : decodeMixedFrame bytes = some (.list req, rest)) :
    ∃ (wire : Bytes) (argv : List Bytes), Frame wire argv ∧ bytes = wire ++ rest ∧
      Silmaril.Servers.Redis.WireHistory.decode argv =
        .ok (Silmaril.Servers.Redis.WireHistory.ofList req) := by
  unfold decodeMixedFrame at h
  match hrf : readFrame bytes with
  | .error _ => simp [hrf] at h
  | .ok (argv, rest') =>
    simp only [hrf] at h
    match hcl : classifyArgv argv with
    | none => simp [hcl] at h
    | some (.generated _) => simp [hcl] at h
    | some (.legacy request) =>
      simp [hcl] at h
      match hir : isListRequest request with
      | none => simp [hir] at h
      | some listReq =>
        simp [hir] at h
        -- h : listReq = req ∧ rest' = rest; obtain ⟨rfl, rfl⟩ eliminates req and rest
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨wire, hframe, hbytes⟩ := (readFrame_iff bytes argv rest').mp hrf
        have hwire := decode_of_classifyArgv_legacy hcl
        have hreq_form : request = Silmaril.Servers.Redis.WireHistory.ofList listReq := by
          unfold isListRequest at hir
          split at hir <;> simp_all
        rw [hreq_form] at hwire
        exact ⟨wire, argv, hframe, hbytes, hwire⟩

/-! ## decodeMixedLog forward: executable → FramedSlots -/

/-- The decoded list length equals `n`. -/
theorem decodeMixedLog_length :
    ∀ {bytes : Bytes} {n : Nat} {slots : List MixedSlot} {suffix : Bytes},
    decodeMixedLog bytes n = some (slots, suffix) → slots.length = n
  | _, 0, _, _, h => by simp [decodeMixedLog] at h; exact h.1 ▸ rfl
  | bytes, n + 1, _, _, h => by
    simp only [decodeMixedLog] at h
    match hdf : decodeMixedFrame bytes with
    | none => simp [hdf, bind, Option.bind] at h
    | some (slot, rest) =>
      simp [hdf, bind, Option.bind] at h
      match hlog : decodeMixedLog rest n with
      | none => simp [hlog, bind, Option.bind] at h
      | some (restSlots, restSuffix) =>
        simp [hlog] at h
        obtain ⟨rfl, _⟩ := h
        simp [decodeMixedLog_length hlog]

/-- `decodeMixedLog` succeeding implies `FramedSlots`. -/
private theorem decodeMixedLog_framedSlots :
    ∀ {bytes : Bytes} {n : Nat} {slots : List MixedSlot} {suffix : Bytes},
    decodeMixedLog bytes n = some (slots, suffix) →
    FramedSlots bytes slots suffix
  | _, 0, _, _, h => by
    simp [decodeMixedLog] at h
    exact h.1 ▸ h.2 ▸ .nil _
  | bytes, n + 1, _, _, h => by
    simp only [decodeMixedLog] at h
    match hdf : decodeMixedFrame bytes with
    | none => simp [hdf, bind, Option.bind] at h
    | some (slot, rest) =>
      simp [hdf, bind, Option.bind] at h
      match hlog : decodeMixedLog rest n with
      | none => simp [hlog, bind, Option.bind] at h
      | some (restSlots, restSuffix) =>
        simp [hlog] at h
        obtain ⟨rfl, rfl⟩ := h
        have hframed_rest := decodeMixedLog_framedSlots hlog
        match slot with
        | .generated cmd =>
          obtain ⟨wire, argv, hframe, hbytes, hdec⟩ :=
            decodeMixedFrame_generated_inv hdf
          rw [hbytes]; exact .generated hframe hdec hframed_rest
        | .list req =>
          obtain ⟨wire, argv, hframe, hbytes, hdec⟩ :=
            decodeMixedFrame_list_inv hdf
          rw [hbytes]; exact .list hframe hdec hframed_rest

/-! ## decodeMixedLog iff -/

/-- The executable `decodeMixedLog` agrees with `FramedSlots` from #9710:
the log decodes iff the bytes frame the slots with matching length.

The forward direction analyzes each `decodeMixedFrame` call to extract
the wire frame and classification; the backward direction uses
`decodeMixedFrame_of_generated` and `decodeMixedFrame_of_list` to
reconstruct the executable from `FramedSlots` constructors. -/
theorem decodeMixedLog_iff (bytes : Bytes) (n : Nat) (slots : List MixedSlot)
    (suffix : Bytes) :
    decodeMixedLog bytes n = some (slots, suffix) ↔
      FramedSlots bytes slots suffix ∧ slots.length = n :=
  ⟨fun h => ⟨decodeMixedLog_framedSlots h, decodeMixedLog_length h⟩,
   fun ⟨hf, hl⟩ => hl ▸ framedSlots_decodeMixedLog hf⟩

/-! ## decodeMixedPrefix iff -/

/-- The executable `decodeMixedPrefix` agrees with the relational
`MixedPrefixSpec`: the prefix parses iff the MULTI frame, mixed slot log
and EXEC frame all exist and compose in order. -/
theorem decodeMixedPrefix_iff (bytes : Bytes) (n : Nat) (slots : List MixedSlot)
    (suffix : Bytes) :
    decodeMixedPrefix bytes n = some (slots, suffix) ↔
      MixedPrefixSpec bytes n slots suffix := by
  constructor
  · -- Forward: executable → relational
    intro h
    unfold decodeMixedPrefix at h
    match hm : readMulti bytes with
    | none => simp [hm, bind, Option.bind] at h
    | some afterMulti =>
      simp [hm, bind, Option.bind] at h
      match hlog : decodeMixedLog afterMulti n with
      | none => simp [hlog, bind, Option.bind] at h
      | some (decoded, afterQueue) =>
        simp [hlog, bind, Option.bind] at h
        match he : readExec afterQueue with
        | none => simp [he] at h
        | some sfx =>
          simp [he] at h
          obtain ⟨hslots, hsuffix⟩ := h
          subst hslots; subst hsuffix
          obtain ⟨multiWire, hMultiFrame, hBytes⟩ := (readMulti_iff bytes afterMulti).mp hm
          have ⟨hframed, hlen⟩ := (decodeMixedLog_iff afterMulti n decoded afterQueue).mp hlog
          obtain ⟨execWire, hExecFrame, hAfterQueue⟩ := (readExec_iff afterQueue sfx).mp he
          exact ⟨multiWire, afterMulti, execWire, afterQueue,
            hMultiFrame, hBytes, hframed, hlen, hExecFrame, hAfterQueue⟩
  · -- Backward: relational → executable
    intro ⟨multiWire, afterMulti, execWire, afterQueue,
      hMultiFrame, hBytes, hFramed, hLen, hExecFrame, hAfterQueue⟩
    unfold decodeMixedPrefix
    have hm := (readMulti_iff bytes afterMulti).mpr ⟨multiWire, hMultiFrame, hBytes⟩
    have hlog := (decodeMixedLog_iff afterMulti n slots afterQueue).mpr ⟨hFramed, hLen⟩
    have he := (readExec_iff afterQueue suffix).mpr ⟨execWire, hExecFrame, hAfterQueue⟩
    simp [bind, Option.bind, hm, hlog, he]

/-! ## wireMixedExecReplay iff -/

/-- **End-to-end wire mixed EXEC replay iff.** `wireMixedExecReplay` succeeds
iff:

1. The wire bytes contain a MULTI frame, `n` eligible mixed frames and an EXEC
   frame (`MixedPrefixSpec`, which reuses `FramedSlots` from #9710)
2. The decoded FIFO is nonempty (head :: tail with length = n)
3. `BatchResult` from #9710 holds for the batch, shared snapshot and store

This inherits the `TypedExec.atomicWith` bridge: `BatchResult` is equivalent to
`TypedExec.atomicWith (slotAtomic ...)` by `atomicWith_iff_mixedExecBatch`
from #9710. -/
theorem wireMixedExecReplay_iff (limits : Limits) (store₀ : Store) (bytes : Bytes)
    (n : Nat) (hn : 0 < n) (now : UInt64)
    (replies : List Response) (store₁ : Store) (suffix : Bytes) :
    wireMixedExecReplay limits store₀ bytes n hn now = some (replies, store₁, suffix) ↔
      WireMixedExecSpec limits store₀ bytes n now replies store₁ suffix := by
  constructor
  · -- Forward: executable → spec
    intro h
    unfold wireMixedExecReplay at h
    simp [bind, Option.bind] at h
    match hpre : decodeMixedPrefix bytes n with
    | none => simp [hpre, bind, Option.bind] at h
    | some (slots, suffix') =>
      simp [hpre, bind, Option.bind] at h
      have hspec := (decodeMixedPrefix_iff bytes n slots suffix').mp hpre
      match slots with
      | [] => simp at h
      | head :: tail =>
        simp at h
        obtain ⟨hreplies, hstore, hsuffix⟩ := h
        subst hreplies; subst hstore; subst hsuffix
        exact ⟨head, tail, hspec,
          (mixedExecBatch_iff limits now store₀ ⟨head, tail⟩ _ _).mpr rfl⟩
  · -- Backward: spec → executable
    intro ⟨head, tail, hspec, hbatch⟩
    unfold wireMixedExecReplay
    have hpre := (decodeMixedPrefix_iff bytes n (head :: tail) suffix).mpr hspec
    have hexec := (mixedExecBatch_iff limits now store₀ ⟨head, tail⟩ replies store₁).mp hbatch
    simp [bind, Option.bind, hpre, hexec]

/-! ## Corollary: wire replay implies TypedExec.atomicWith -/

/-- **Corollary: wire replay implies a single atomic outer EXEC step.**

If `wireMixedExecReplay` succeeds, the decoded mixed FIFO satisfies
`TypedExec.atomicWith (slotAtomic ...)` with the exact replies
and final store. The decoded slots, their `MixedPrefixSpec` framing and the
`TypedExec.atomicWith` witness are all returned.

This composes `wireMixedExecReplay_iff` with `atomicWith_iff_mixedExecBatch`
from #9710. -/
theorem wireMixedExec_atomicWith {limits : Limits} {store₀ : Store} {bytes : Bytes}
    {n : Nat} {hn : 0 < n} {now : UInt64}
    {replies : List Response} {store₁ : Store} {suffix : Bytes}
    (h : wireMixedExecReplay limits store₀ bytes n hn now = some (replies, store₁, suffix)) :
    ∃ (head : MixedSlot) (tail : List MixedSlot),
      MixedPrefixSpec bytes n (head :: tail) suffix ∧
      Silmaril.Servers.Redis.Data.TypedExec.atomicWith (slotAtomic limits now) store₀
        (.exec (head :: tail)) (.exec replies) store₁ := by
  have hspec := (wireMixedExecReplay_iff limits store₀ bytes n hn now replies store₁ suffix).mp h
  obtain ⟨head, tail, hprefix, hbatch⟩ := hspec
  exact ⟨head, tail, hprefix,
    (atomicWith_iff_mixedExecBatch limits now store₀ ⟨head, tail⟩ replies store₁).mpr
      ((mixedExecBatch_iff limits now store₀ ⟨head, tail⟩ replies store₁).mp hbatch)⟩

end Silmaril.Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Exec.Wire
