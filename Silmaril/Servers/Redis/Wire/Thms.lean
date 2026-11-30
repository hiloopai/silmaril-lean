module

public import Silmaril.Servers.Redis.Wire.Defs
import Silmaril.Proofs.Servers.Redis.Wire.Reader

public section

namespace Silmaril.Servers.Redis.Wire

/-- Soundness and completeness for one inline frame with an arbitrary suffix. -/
theorem Inline.readFrame_iff (bytes : Bytes) (argv : List Bytes) (rest : Bytes) :
    Inline.readFrame bytes = .ok (argv, rest) ↔
      ∃ wire, Inline.Frame wire argv ∧ bytes = wire ++ rest :=
  Proofs.Servers.Redis.Wire.Inline.readFrame_iff bytes argv rest

/-- Incomplete input is exactly an in-profile prefix still waiting for LF. -/
theorem Inline.readFrame_incomplete_iff (bytes : Bytes) :
    Inline.readFrame bytes = .error .incomplete ↔ Inline.Grammar.LinePrefix bytes :=
  Proofs.Servers.Redis.Wire.Inline.readFrame_incomplete_iff bytes

/-- Invalid input has neither a line still waiting for LF nor a grammatical first frame. -/
theorem Inline.readFrame_invalid_iff (bytes : Bytes) :
    Inline.readFrame bytes = .error .invalid ↔
      ¬ Inline.Grammar.LinePrefix bytes ∧
        ¬ ∃ wire argv rest, Inline.Frame wire argv ∧ bytes = wire ++ rest :=
  Proofs.Servers.Redis.Wire.Inline.readFrame_invalid_iff bytes

theorem readFrameAt_iff (maxBulkLen : Nat) (bytes : Bytes) (argv : List Bytes) (rest : Bytes) :
    readFrameAt maxBulkLen bytes = .ok (argv, rest) ↔
      ∃ wire, FrameAt maxBulkLen wire argv ∧ bytes = wire ++ rest :=
  Proofs.Servers.Redis.Wire.readFrameAt_iff maxBulkLen bytes argv rest

/-- The dispatcher recognizes exactly one selected frame and consumes precisely its bytes. -/
theorem readFrame_iff (bytes : Bytes) (argv : List Bytes) (rest : Bytes) :
    readFrame bytes = .ok (argv, rest) ↔
      ∃ wire, Frame wire argv ∧ bytes = wire ++ rest :=
  readFrameAt_iff Resp.maxBulkLength bytes argv rest

/-- Every completed frame consumes at least one byte. -/
theorem readFrame_progress {bytes : Bytes} {argv : List Bytes} {rest : Bytes}
    (h : readFrame bytes = .ok (argv, rest)) : rest.length < bytes.length :=
  Proofs.Servers.Redis.Wire.readFrame_progress h

/-- Appending bytes after a completed frame extends only its unconsumed suffix. -/
theorem readFrame_append {bytes : Bytes} {argv : List Bytes} {rest : Bytes}
    (h : readFrame bytes = .ok (argv, rest)) (more : Bytes) :
    readFrame (bytes ++ more) = .ok (argv, rest ++ more) := by
  obtain ⟨wire, frame, rfl⟩ := (readFrame_iff ..).mp h
  exact (readFrame_iff ..).mpr ⟨wire, frame, List.append_assoc ..⟩

end Silmaril.Servers.Redis.Wire
