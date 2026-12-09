module

public import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec.Wire.Defs
import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec.Thms
import Silmaril.Servers.Redis.StreamArgv.ClockedGenerated.Thms
import Silmaril.Servers.Redis.Wire.Thms

set_option linter.unusedSimpArgs false

public section

namespace Silmaril.Proofs.Servers.Redis.Data.Stream.Generated.ClockedExec.Wire

open Silmaril.Servers.Redis (Bytes)
open Silmaril.Servers.Redis.Data
open Silmaril.Servers.Redis.Data.Stream
open Silmaril.Servers.Redis.Data.Stream.Generated
open Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec
open Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec.Wire
open Silmaril.Servers.Redis.StreamArgv
open Silmaril.Servers.Redis.Wire (readFrame_iff)

/-! ## readMulti ↔ MultiFrame -/

theorem readMulti_iff (bytes sfx : Bytes) :
    readMulti bytes = some sfx ↔
      ∃ multiWire, MultiFrame multiWire ∧ bytes = multiWire ++ sfx := by
  constructor
  · intro h
    unfold readMulti at h
    split at h <;> simp at h
    case _ argv rest hread =>
      obtain ⟨hm, hrst⟩ := h
      subst hrst
      obtain ⟨wire, hframe, heq⟩ := (readFrame_iff bytes argv rest).mp hread
      exact ⟨wire, ⟨argv, hframe, hm⟩, heq⟩
  · intro ⟨multiWire, ⟨argv, hframe, hmulti⟩, heq⟩
    unfold readMulti
    rw [(readFrame_iff bytes argv sfx).mpr ⟨multiWire, hframe, heq⟩]
    simp [hmulti]

theorem readExec_iff (bytes sfx : Bytes) :
    readExec bytes = some sfx ↔
      ∃ execWire, ExecFrame execWire ∧ bytes = execWire ++ sfx := by
  constructor
  · intro h
    unfold readExec at h
    split at h <;> simp at h
    case _ argv rest hread =>
      obtain ⟨he, hrst⟩ := h
      subst hrst
      obtain ⟨wire, hframe, heq⟩ := (readFrame_iff bytes argv rest).mp hread
      exact ⟨wire, ⟨argv, hframe, he⟩, heq⟩
  · intro ⟨execWire, ⟨argv, hframe, hexec⟩, heq⟩
    unfold readExec
    rw [(readFrame_iff bytes argv sfx).mpr ⟨execWire, hframe, heq⟩]
    simp [hexec]

/-! ## decodePrefix ↔ PrefixSpec -/

theorem decodePrefix_iff (bytes : Bytes) (n : Nat) (commands : List Generated.Command)
    (suffix : Bytes) :
    decodePrefix bytes n = some (commands, suffix) ↔ PrefixSpec bytes n commands suffix := by
  constructor
  · -- Forward: executable → relational
    intro h
    unfold decodePrefix at h
    match hm : readMulti bytes with
    | none => simp [hm, bind, Option.bind] at h
    | some afterMulti =>
      simp [hm, bind, Option.bind] at h
      match hlog : ClockedGenerated.decodeLog afterMulti n with
      | none => simp [hlog, bind, Option.bind] at h
      | some (cmds, afterQueue) =>
        simp [hlog, bind, Option.bind] at h
        match he : readExec afterQueue with
        | none => simp [he] at h
        | some sfx =>
          simp [he] at h
          obtain ⟨hcmds, hsuffix⟩ := h
          subst hcmds; subst hsuffix
          obtain ⟨multiWire, hMultiFrame, hBytes⟩ := (readMulti_iff _ _).mp hm
          have hdeclog := (ClockedGenerated.decodeLog_iff afterMulti n cmds afterQueue).mp hlog
          obtain ⟨execWire, hExecFrame, hAfterQueue⟩ := (readExec_iff _ _).mp he
          exact ⟨multiWire, afterMulti, execWire, afterQueue,
            hMultiFrame, hBytes, hdeclog, hExecFrame, hAfterQueue⟩
  · -- Backward: relational → executable
    intro ⟨multiWire, afterMulti, execWire, afterQueue,
      hMultiFrame, hBytes, hQueue, hExecFrame, hAfterQueue⟩
    unfold decodePrefix
    have hm := (readMulti_iff bytes afterMulti).mpr ⟨multiWire, hMultiFrame, hBytes⟩
    have hlog := (ClockedGenerated.decodeLog_iff afterMulti n commands afterQueue).mpr hQueue
    have he := (readExec_iff afterQueue suffix).mpr ⟨execWire, hExecFrame, hAfterQueue⟩
    simp [bind, Option.bind, hm, hlog, he]

/-! ## wireExecReplay ↔ WireExecSpec -/

theorem wireExecReplay_iff (store₀ : Store) (bytes : Bytes) (n : Nat) (hn : 0 < n)
    (now : UInt64) (replies : List Response) (store₁ : Store) (suffix : Bytes) :
    wireExecReplay store₀ bytes n hn now = some (replies, store₁, suffix) ↔
      WireExecSpec store₀ bytes n now replies store₁ suffix := by
  constructor
  · -- Forward: executable → spec
    intro h
    unfold wireExecReplay at h
    simp [bind, Option.bind] at h
    match hpre : decodePrefix bytes n with
    | none => simp [hpre, bind, Option.bind] at h
    | some (commands, suffix') =>
      simp [hpre, bind, Option.bind] at h
      have hspec := (decodePrefix_iff bytes n commands suffix').mp hpre
      match commands with
      | [] => simp at h
      | head :: tail =>
        simp at h
        obtain ⟨hreplies, hstore, hsuffix⟩ := h
        subst hreplies; subst hstore; subst hsuffix
        have hlen : (head :: tail).length = n := by
          obtain ⟨_, afterMulti, _, afterQueue, _, _, hQueue, _, _⟩ := hspec
          exact ClockedGenerated.decodeLog_length
            ((ClockedGenerated.decodeLog_iff afterMulti n (head :: tail) afterQueue).mpr hQueue)
        exact ⟨head, tail, hspec, hlen, (execBatch_iff now store₀ ⟨head, tail⟩ _ _).mpr ⟨rfl, rfl⟩⟩
  · -- Backward: spec → executable
    intro ⟨head, tail, hspec, _hlen, hexecResult⟩
    unfold wireExecReplay
    have hpre := (decodePrefix_iff bytes n (head :: tail) suffix).mpr hspec
    rw [execBatch_iff] at hexecResult
    obtain ⟨hreplies, hstore⟩ := hexecResult
    simp [bind, Option.bind, hpre]
    -- hreplies : execResponses ... = replies  (which is definitionally (execBatch ...).1)
    -- hstore : (execBatch ...).2 = store₁
    exact ⟨hreplies, hstore⟩

/-! ## Corollary: wire replay implies TypedExec.atomicWith -/

theorem wireExec_atomicWith {store₀ : Store} {bytes : Bytes} {n : Nat} {hn : 0 < n}
    {now : UInt64} {replies : List Response} {store₁ : Store} {suffix : Bytes}
    (h : wireExecReplay store₀ bytes n hn now = some (replies, store₁, suffix)) :
    ∃ (head : Generated.Command) (tail : List Generated.Command),
      PrefixSpec bytes n (head :: tail) suffix ∧
      TypedExec.atomicWith (Silmaril.Servers.State.Atomic.ofFun (slotStep now)) store₀
        (.exec (head :: tail)) (.exec replies) store₁ := by
  have hspec := (wireExecReplay_iff store₀ bytes n hn now replies store₁ suffix).mp h
  obtain ⟨head, tail, hprefix, _hlen, hexec⟩ := hspec
  exact ⟨head, tail, hprefix,
    (execResult_iff_atomicWith now store₀ ⟨head, tail⟩ replies store₁).mp hexec⟩

/-! ## Corollary: wire replay yields FIFO + legal BatchResult with origin recovery -/

theorem wireExec_fifoOrigin {store₀ : Store} {bytes : Bytes} {n : Nat} {hn : 0 < n}
    {now : UInt64} {replies : List Response} {store₁ : Store} {suffix : Bytes}
    (h : wireExecReplay store₀ bytes n hn now = some (replies, store₁, suffix)) :
    ∃ (head : Generated.Command) (tail : List Generated.Command)
      (ops : List (Silmaril.Servers.State.Op (UInt64 × Generated.Command) Response)),
      PrefixSpec bytes n (head :: tail) suffix ∧
      BatchResult now store₀ ⟨head, tail⟩ ops store₁ ∧
      ops.map Silmaril.Servers.State.Op.resp = replies ∧
      ∀ i, originIndex ops i = (head :: tail)[i]? := by
  have hspec := (wireExecReplay_iff store₀ bytes n hn now replies store₁ suffix).mp h
  obtain ⟨head, tail, hprefix, _hlen, hexec⟩ := hspec
  obtain ⟨ops, hbatch, hreplies⟩ := hexec
  exact ⟨head, tail, ops, hprefix, hbatch, hreplies,
    fun i => originIndex_eq now store₀ store₁ ⟨head, tail⟩ ops hbatch i⟩

end Silmaril.Proofs.Servers.Redis.Data.Stream.Generated.ClockedExec.Wire
