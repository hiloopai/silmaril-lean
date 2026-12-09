module

public import Silmaril.Formats.Feather.V2.Lz4.Passthrough
import Silmaril.Formats.Feather.V2.Lz4.Thms
import Silmaril.Prelude.Bytes.Thms
-- Kernel evaluation needs the bodies of the private FlatBuffers readers and of
-- `Array.appendList`.
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Init.Data.Array.Basic

public section

namespace Silmaril.Proofs.Formats.Feather.V2.Lz4Passthrough

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.FileReader
open Silmaril.Formats.Feather.V2 Silmaril.Formats.Feather.V2.Lz4
open Silmaril.Formats.Feather.V2.Lz4.Passthrough

theorem read : readAsExpected (readFile {} feather) = true := by decide +kernel

theorem span : spanAsExpected (readFooterSpan {} feather) = true := by decide +kernel

theorem footer : footerAsExpected (readFileFooter {} (feather.slice 536 216)) = true := by
  decide +kernel

theorem envelope : (match readEnvelope {} feather 184 with
    | .ok (.metadata size) => size == 208 | _ => false) = true := by decide +kernel

theorem record :
    metadataAsExpected (BodyCompression.readLz4Metadata {} fields (feather.slice 192 208)) =
      true := by
  decide +kernel

/-- The signed length words at the five descriptors of the exact body. -/
theorem words : feather.wf = true ∧ 400 + 128 ≤ feather.len ∧
    (feather.slice 400 128).readLE 0 8 = some (2 ^ 64 - 1) ∧
    (feather.slice 400 128).readLE 16 8 = some (2 ^ 64 - 1) ∧
    (feather.slice 400 128).readLE 40 8 = some (2 ^ 64 - 1) ∧
    (feather.slice 400 128).readLE 56 8 = some (2 ^ 64 - 1) ∧
    (feather.slice 400 128).readLE 88 8 = some 122 := by
  decide +kernel

private instance : DecidableEq (Except Lz4.Error AbstractTable)
  | .ok a, .ok b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => isFalse nofun
  | .error _, .ok _ => isFalse nofun

theorem rel : Lz4.Rel {} feather expected := by
  have h := read
  unfold readAsExpected at h
  split at h
  · rename_i table hRead
    simp only [decide_eq_true_eq] at h
    rw [← h]
    exact readFile_sound hRead
  · exact absurd h Bool.false_ne_true

/-- The interpretation a length word selects for a nonempty descriptor. -/
def selected (body : KBytes) (wire : Buffer) : BodyCompression.LengthPrefix :=
  match body.readLE wire.offset 8 with
  | some word => if word = 2 ^ 64 - 1 then .literal else .compressed word
  | none => .empty

theorem prefix_eq_selected {body : KBytes} {wire : Buffer}
    {lengthPrefix : BodyCompression.LengthPrefix}
    (holds : lengthPrefix.Wire body wire) (nonempty : 0 < wire.length) :
    lengthPrefix = selected body wire := by
  cases lengthPrefix with
  | empty => simp [BodyCompression.LengthPrefix.Wire] at holds; omega
  | literal =>
    obtain ⟨_, word⟩ := holds
    simp [selected, word]
  | compressed declared =>
    obtain ⟨_, small, word⟩ := holds
    have : declared ≠ 2 ^ 64 - 1 := by omega
    simp [selected, word, this]

/-- Every record witness for the fixture's block takes the `-1` passthrough at
descriptors 0–3 and the compressed branch, declaring 122 bytes, at
descriptor 4. -/
theorem record_prefixes {rows : List Row} (wire : Lz4.RecordWire {} feather fields block rows) :
    wire.buffers.map (·.plan.lengthPrefix) = prefixes := by
  have hSize : wire.metadataSize = 208 := by
    have e := envelope
    have good : readEnvelope {} feather 184 = .ok (.metadata wire.metadataSize) := wire.envelope
    rw [good] at e
    simpa using e
  have hMetadata : wire.metadata = metadata := by
    have e := record
    have good := wire.metadataRead
    simp only [hSize] at good
    have good : BodyCompression.readLz4Metadata {} fields (feather.slice 192 208) =
        .ok wire.metadata := good
    rw [good] at e
    simpa [metadataAsExpected] using e
  obtain ⟨hWf, hInside, w0, w1, w2, w3, w4⟩ := words
  have codec := wire.codec
  rw [hMetadata] at codec
  have sameList : wire.body.toList = (feather.slice 400 128).toList := by
    rw [wire.bodyExact, KBytes.toList_slice _ _ _ hWf hInside]
    rfl
  have sameRead :
      ∀ offset, wire.body.readLE offset 8 = (feather.slice 400 128).readLE offset 8 := by
    intro offset
    rw [KBytes.readLE_eq _ codec.source, KBytes.readLE_eq _ (KBytes.wf_slice _ _ _ hWf hInside),
      sameList]
  have each : ∀ buffer ∈ wire.buffers,
      buffer.plan.lengthPrefix = selected (feather.slice 400 128) buffer.plan.wire := by
    intro buffer member
    have holds := (codec.exact buffer member).1.1
    have inWires : buffer.plan.wire ∈ wires := by
      have descriptors : wire.buffers.map (·.plan.wire) = wires := codec.descriptors
      rw [← descriptors]; exact List.mem_map_of_mem member
    have nonempty : 0 < buffer.plan.wire.length := by
      simp only [wires, List.mem_cons, List.not_mem_nil, or_false] at inWires
      rcases inWires with h | h | h | h | h <;> rw [h] <;> decide
    rw [prefix_eq_selected holds nonempty]
    unfold selected
    rw [sameRead]
  calc wire.buffers.map (·.plan.lengthPrefix)
      = wire.buffers.map (fun buffer => selected (feather.slice 400 128) buffer.plan.wire) :=
        List.map_congr_left each
    _ = (wire.buffers.map (·.plan.wire)).map (selected (feather.slice 400 128)) := by
        rw [List.map_map]; rfl
    _ = prefixes := by
        have descriptors : wire.buffers.map (·.plan.wire) = wires := codec.descriptors
        rw [descriptors]
        simp [wires, prefixes, selected, w0, w1, w2, w3, w4]

/-- Every whole-file witness indexes exactly the fixture's block and fields. -/
theorem outer {table : AbstractTable} (wire : Lz4.WholeWire {} feather table) :
    wire.footer.blocks = [block] ∧ wire.footer.fields = fields := by
  have s := span
  rw [wire.footerSpan] at s
  simp only [spanAsExpected, Bool.and_eq_true, beq_iff_eq] at s
  have f := footer
  rw [← s.1, ← s.2, wire.footerRead] at f
  simpa [footerAsExpected] using f

end Silmaril.Proofs.Formats.Feather.V2.Lz4Passthrough
