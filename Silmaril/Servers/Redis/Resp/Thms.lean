module

public import Silmaril.Servers.Redis.Resp.Defs
import Silmaril.Proofs.Servers.Redis.Resp.Reader

public section

namespace Silmaril.Servers.Redis.Resp

theorem readFrameAt_iff (maxBulkLen : Nat) (bytes : Bytes) (argv : List Bytes) (rest : Bytes) :
    readFrameAt maxBulkLen bytes = .ok (argv, rest) ↔
      ∃ wire, FrameAt maxBulkLen wire argv ∧ bytes = wire ++ rest :=
  Proofs.Servers.Redis.Resp.readFrameAt_iff maxBulkLen bytes argv rest

/-- A successful read consumes precisely one grammatical frame and leaves the remaining bytes. -/
theorem readFrame_iff (bytes : Bytes) (argv : List Bytes) (rest : Bytes) :
    readFrame bytes = .ok (argv, rest) ↔ ∃ wire, Frame wire argv ∧ bytes = wire ++ rest :=
  readFrameAt_iff maxBulkLength bytes argv rest

/-- Appending bytes after a completed frame extends only its unconsumed suffix. -/
theorem readFrame_append {bytes : Bytes} {argv : List Bytes} {rest : Bytes}
    (h : readFrame bytes = .ok (argv, rest)) (more : Bytes) :
    readFrame (bytes ++ more) = .ok (argv, rest ++ more) := by
  obtain ⟨wire, frame, rfl⟩ := (readFrame_iff ..).mp h
  exact (readFrame_iff ..).mpr ⟨wire, frame, List.append_assoc ..⟩

/-- The Option reader recognizes the same frames with the same consumption. -/
theorem parseFrame_iff (bytes : Bytes) (argv : List Bytes) (rest : Bytes) :
    parseFrame? bytes = some (argv, rest) ↔ ∃ wire, Frame wire argv ∧ bytes = wire ++ rest :=
  Proofs.Servers.Redis.Resp.parseFrame_iff bytes argv rest

/-- A complete request parses exactly when its frame and typed command satisfy the grammar. -/
theorem parseRequest_iff (bytes : Bytes) (command : Command) :
    parseRequest bytes = .ok command ↔ Request bytes command :=
  Proofs.Servers.Redis.Resp.parseRequest_iff bytes command

end Silmaril.Servers.Redis.Resp
