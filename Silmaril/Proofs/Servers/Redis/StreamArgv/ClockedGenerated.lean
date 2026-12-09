module

public import Silmaril.Servers.Redis.StreamArgv.ClockedGenerated.Defs
import Silmaril.Servers.Redis.StringArgv.Thms
import Silmaril.Servers.Redis.Wire.Thms
import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.StreamArgv.ClockedGenerated

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.StreamArgv
open Silmaril.Servers.Redis.StreamArgv.ClockedGenerated

theorem decode_of_spec {args : List Bytes} {cmd : Data.Stream.Generated.Command}
    (parsed : ClockedGenerated.Spec args cmd) :
    ClockedGenerated.decodeArgs args = some (.ok cmd) := by
  cases parsed with
  | bare notNomk specEq pairs within =>
    simp [ClockedGenerated.decodeArgs, notNomk, specEq, ClockedGenerated.readEntry,
      StreamArgv.Generated.readEntry,
      StringArgv.pairs_iff.mpr pairs, Nat.not_lt_of_ge within,
      require, Option.elim, bind, Except.bind, pure, Except.pure]
  | nomkstream nomk specEq pairs within =>
    simp [ClockedGenerated.decodeArgs, nomk, specEq, ClockedGenerated.readEntry,
      StreamArgv.Generated.readEntry,
      StringArgv.pairs_iff.mpr pairs, Nat.not_lt_of_ge within,
      require, Option.elim, bind, Except.bind, pure, Except.pure]

private theorem readEntry_ok {payload : List Bytes} {fv : Bytes × Bytes × List (Bytes × Bytes)}
    (h : ClockedGenerated.readEntry payload = .ok fv) :
    ∃ field value rest fields,
      payload = field :: value :: rest ∧
      StringArgv.Grammar.Pairs rest fields ∧
      payloadSize payload ≤ maxEntryBytes ∧
      fv = (field, value, fields) := by
  simp [ClockedGenerated.readEntry, StreamArgv.Generated.readEntry, require, bind, Except.bind] at h
  match payload, h with
  | field :: value :: rest, h =>
    cases hpairs : StringArgv.Internal.readPairs rest [] with
    | none => simp [hpairs, Option.elim] at h
    | some fields =>
      simp only [hpairs, Option.elim] at h
      by_cases hsize : payloadSize (field :: value :: rest) > maxEntryBytes
      · simp [hsize] at h
      · simp only [hsize, ↓reduceIte, Except.ok.injEq] at h
        exact ⟨field, value, rest, fields, rfl, StringArgv.pairs_iff.mp hpairs,
               Nat.le_of_not_gt hsize, h.symm⟩

theorem spec_of_decode {args : List Bytes} {cmd : Data.Stream.Generated.Command}
    (h : ClockedGenerated.decodeArgs args = some (.ok cmd)) :
    ClockedGenerated.Spec args cmd := by
  match args with
  | [] => simp [ClockedGenerated.decodeArgs] at h
  | [_] => simp [ClockedGenerated.decodeArgs] at h
  | key :: token :: payload =>
    unfold ClockedGenerated.decodeArgs at h
    by_cases hNomk : ListArgv.Keyword token "NOMKSTREAM"
    · simp only [hNomk, ↓reduceIte] at h
      match payload, h with
      | token' :: payload', h =>
        cases hSpec : ClockedGenerated.idSpec? token' with
        | none => simp [hSpec] at h
        | some spec =>
          simp only [hSpec] at h
          cases hEntry : ClockedGenerated.readEntry payload' with
          | error e => simp [hEntry] at h
          | ok fv =>
            obtain ⟨field, value, rest, fields, hpay, hpairs, hsize, hfv⟩ := readEntry_ok hEntry
            subst hpay; subst hfv
            simp [hEntry] at h
            cases h
            exact .nomkstream hNomk hSpec hpairs hsize
    · simp only [hNomk, ↓reduceIte] at h
      cases hSpec : ClockedGenerated.idSpec? token with
      | none => simp [hSpec] at h
      | some spec =>
        simp only [hSpec] at h
        cases hEntry : ClockedGenerated.readEntry payload with
        | error e => simp [hEntry] at h
        | ok fv =>
          obtain ⟨field, value, rest, fields, hpay, hpairs, hsize, hfv⟩ := readEntry_ok hEntry
          subst hpay; subst hfv
          simp [hEntry] at h
          cases h
          exact .bare hNomk hSpec hpairs hsize

theorem decode_iff (args : List Bytes) (cmd : Data.Stream.Generated.Command) :
    ClockedGenerated.decodeArgs args = some (.ok cmd) ↔ ClockedGenerated.Spec args cmd :=
  ⟨spec_of_decode, decode_of_spec⟩

theorem decode_full_iff {word : Bytes} {args : List Bytes} {cmd : Data.Stream.Generated.Command}
    (name : foldName word = Name.xadd.token) :
    ClockedGenerated.decode (word :: args) = some (.ok cmd) ↔ ClockedGenerated.Spec args cmd := by
  simp [ClockedGenerated.decode, name, decode_iff]

/-- Wire replay iff: `wireReplay` succeeds iff `decodeLog` decodes commands from the
wire bytes and `ClockedReplay.replayResponses` produces the responses from the
timestamp-command pairing.

This composes the framing (via `Wire.readFrame` inside `decodeFrame`), the decoder (via
`decode` inside `decodeFrame`), and the typed replay (`ClockedReplay.replayTrace`). -/
theorem wireReplay_iff (store : Data.Store) (bytes : Bytes) (timestamps : List UInt64)
    (responses : List Data.Response) (store' : Data.Store) (suffix : Bytes) :
    ClockedGenerated.wireReplay store bytes timestamps = some (responses, store', suffix) ↔
    ∃ commands : List Data.Stream.Generated.Command,
      ClockedGenerated.decodeLog bytes timestamps.length = some (commands, suffix) ∧
      responses = Data.Stream.Generated.ClockedReplay.replayResponses store
        (timestamps.zip commands) ∧
      store' = (Data.Stream.Generated.ClockedReplay.replayTrace store
        (timestamps.zip commands)).2 := by
  unfold ClockedGenerated.wireReplay Data.Stream.Generated.ClockedReplay.replayResponses
  constructor
  · intro h
    match hDec : ClockedGenerated.decodeLog bytes timestamps.length with
    | none => simp [hDec, bind, Option.bind] at h
    | some (commands, suffix') =>
      refine ⟨commands, ?_, ?_, ?_⟩
      · simp only [hDec, bind, Option.bind] at h; injection h with h
        congr 1; congr 1; exact (Prod.mk.inj (Prod.mk.inj h).2).2
      · simp only [hDec, bind, Option.bind] at h; injection h with h
        exact (Prod.mk.inj h).1.symm
      · simp only [hDec, bind, Option.bind] at h; injection h with h
        exact (Prod.mk.inj (Prod.mk.inj h).2).1.symm
  · intro ⟨commands, hDec, hResp, hStore⟩
    simp only [hDec, hResp, hStore, bind, Option.bind, pure]

/-! ## Relational specification for decodeLog -/

theorem decodeLog_of_spec {bytes : Bytes} {n : Nat}
    {cmds : List Data.Stream.Generated.Command} {suffix : Bytes}
    (h : ClockedGenerated.DecodeLogSpec bytes n cmds suffix) :
    ClockedGenerated.decodeLog bytes n = some (cmds, suffix) := by
  induction h with
  | nil => simp [ClockedGenerated.decodeLog]
  | @cons bytes wire argv rest cmd cmds suffix n hFrame hBytes hDec hRest ih =>
    simp only [ClockedGenerated.decodeLog]
    -- Establish decodeFrame result via Wire.readFrame + decode
    have hRead : ClockedGenerated.decodeFrame bytes = .ok (some (.ok cmd), rest) := by
      unfold ClockedGenerated.decodeFrame
      have hWire := (Wire.readFrame_iff bytes argv rest).mpr ⟨wire, hFrame, hBytes⟩
      rw [hWire]; simp [hDec]
    simp only [hRead, bind, Option.bind, ih, pure]

theorem spec_of_decodeLog {bytes : Bytes} {n : Nat}
    {cmds : List Data.Stream.Generated.Command} {suffix : Bytes}
    (h : ClockedGenerated.decodeLog bytes n = some (cmds, suffix)) :
    ClockedGenerated.DecodeLogSpec bytes n cmds suffix := by
  induction n generalizing bytes cmds with
  | zero =>
    simp [ClockedGenerated.decodeLog] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .nil _
  | succ n ih =>
    simp only [ClockedGenerated.decodeLog, ClockedGenerated.decodeFrame, bind, Option.bind] at h
    match hRead : Wire.readFrame bytes with
    | .error _ => simp [hRead] at h
    | .ok (argv, rest) =>
      simp only [hRead] at h
      match hDec : ClockedGenerated.decode argv with
      | none => simp [hDec] at h
      | some (.error _) => simp [hDec] at h
      | some (.ok cmd) =>
        simp only [hDec] at h
        match hRec : ClockedGenerated.decodeLog rest n with
        | none => simp [hRec] at h
        | some (cmds', suffix') =>
          simp only [hRec] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨wire, frame, rfl⟩ := (Wire.readFrame_iff ..).mp hRead
          exact .cons frame rfl hDec (ih hRec)

theorem decodeLog_iff (bytes : Bytes) (n : Nat)
    (cmds : List Data.Stream.Generated.Command) (suffix : Bytes) :
    ClockedGenerated.decodeLog bytes n = some (cmds, suffix) ↔
    ClockedGenerated.DecodeLogSpec bytes n cmds suffix :=
  ⟨spec_of_decodeLog, decodeLog_of_spec⟩

/-- The number of decoded commands equals the requested count. -/
theorem decodeLog_length {bytes : Bytes} {n : Nat}
    {cmds : List Data.Stream.Generated.Command} {suffix : Bytes}
    (h : ClockedGenerated.decodeLog bytes n = some (cmds, suffix)) :
    cmds.length = n := by
  induction n generalizing bytes cmds with
  | zero =>
    simp [ClockedGenerated.decodeLog] at h
    exact h.1 ▸ rfl
  | succ n ih =>
    have hSpec := spec_of_decodeLog h
    match hSpec with
    | .cons _ _ _ hRest =>
      simp [List.length_cons, ih (decodeLog_of_spec hRest)]

/-- When decoded command count equals timestamp count, `List.zip` preserves all elements. -/
theorem zip_length_eq {timestamps : List UInt64}
    {cmds : List Data.Stream.Generated.Command}
    (h : cmds.length = timestamps.length) :
    (timestamps.zip cmds).length = timestamps.length := by
  simp [List.length_zip, h]

/-! ## End-to-end wire replay specification -/

/-- End-to-end wire replay specification: `wireReplay` succeeds iff the wire bytes contain
a valid serial log matching the relational `DecodeLogSpec`, and the resulting trace satisfies
the relational `TraceResult` from `ClockedReplay`. This composes:

1. `Wire.Frame` (wire framing grammar, via `readFrame_iff`)
2. `ClockedGenerated.decode` / `Spec` (argv grammar, via `decode_full_iff`)
3. `ClockedReplay.TraceResult` (relational sequential execution, via `replayTrace_iff`)

Prefix semantics: when `timestamps.length < frames available`, only
`timestamps.length` frames are consumed and the rest remain as suffix. -/
theorem wireReplay_spec (store : Data.Store) (bytes : Bytes) (timestamps : List UInt64)
    (responses : List Data.Response) (store' : Data.Store) (suffix : Bytes) :
    ClockedGenerated.wireReplay store bytes timestamps = some (responses, store', suffix) ↔
    ∃ cmds : List Data.Stream.Generated.Command,
      ClockedGenerated.DecodeLogSpec bytes timestamps.length cmds suffix ∧
      ∃ ops, Data.Stream.Generated.ClockedReplay.TraceResult store (timestamps.zip cmds) ops store' ∧
        ops.map Silmaril.Servers.State.Op.resp = responses := by
  rw [wireReplay_iff]
  constructor
  · intro ⟨cmds, hDec, hResp, hStore⟩
    refine ⟨cmds, (decodeLog_iff ..).mp hDec, ?_⟩
    rw [Data.Stream.Generated.ClockedReplay.replayTrace_iff]
    exact ⟨hResp.symm, hStore.symm⟩
  · intro ⟨cmds, hSpec, hTrace⟩
    refine ⟨cmds, (decodeLog_iff ..).mpr hSpec, ?_, ?_⟩
    · exact ((Data.Stream.Generated.ClockedReplay.replayTrace_iff ..).mp hTrace).1.symm
    · exact ((Data.Stream.Generated.ClockedReplay.replayTrace_iff ..).mp hTrace).2.symm

end Silmaril.Proofs.Servers.Redis.StreamArgv.ClockedGenerated
