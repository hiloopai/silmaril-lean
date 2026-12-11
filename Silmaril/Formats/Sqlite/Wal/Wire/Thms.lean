module

public import Silmaril.Formats.Sqlite.Wal.Wire.Defs
public import Silmaril.Formats.Sqlite.Wal.Thms
import Silmaril.Proofs.Formats.Sqlite.Wal.Wire.Laws

/-! # SQLite WAL wire conformance and transaction boundaries -/

public section
namespace Silmaril.Formats.Sqlite.Wal.Wire

theorem validPageSize_eq_file (n : Nat) : Wal.validPageSize n = File.validPageSize n := rfl

theorem Raw.frame?_isSome (r : Raw) (k : Nat) :
    (r.frame? k).isSome ↔ 1 ≤ k ∧ k ≤ frameCount r.source (Header.read r.source) :=
  Silmaril.Proofs.Formats.Sqlite.Wal.Wire.frame_iff r k

theorem Raw.frame?_fields {r : Raw} {k : Nat} {f : Frame} (e : r.frame? k = some f) :
    let b := r.source
    let h := Header.read b
    let off := frameOffset h k
    f.pageNumber = pageNumber b h k ∧ f.commitSize = commitSize b h k ∧
      f.salt1 = be32 b (off + 8) ∧ f.salt2 = be32 b (off + 12) ∧
      f.stored = storedSum b h k ∧ f.page.source.data = b ∧
      f.page.start = off + frameHeaderSize ∧ f.page.length = h.pageSize :=
  Silmaril.Proofs.Formats.Sqlite.Wal.Wire.frame_fields e

theorem Valid.unique {b : ByteArray} {l l' : Log} (v : Valid b l) (v' : Valid b l') : l = l' :=
  Silmaril.Proofs.Formats.Sqlite.Wal.Wire.unique v v'

theorem recognize?_iff (maxBytes : Nat) (b : ByteArray) (l : Log) :
    recognize? maxBytes b = some l ↔ b.size ≤ maxBytes ∧ Valid b l :=
  Silmaril.Proofs.Formats.Sqlite.Wal.Wire.recognize_iff maxBytes b l

theorem recognizeWhole?_iff (maxBytes : Nat) (b : ByteArray) (l : Log) :
    recognizeWhole? maxBytes b = some l ↔ b.size ≤ maxBytes ∧ Whole b l := by
  simp [recognizeWhole?, Option.filter_eq_some_iff, recognize?_iff, Whole, and_assoc]

theorem transaction?_iff {b : ByteArray} {l : Log} (v : Valid b l) (before mark : Nat) :
    transaction? b l mark = some before ↔ Transaction b l.header before mark :=
  Silmaril.Proofs.Formats.Sqlite.Wal.Wire.transaction_iff v before mark

/-- Coverage is a separate premise about the supplied checkpoint base. -/
theorem Checked.coherent (c : Checked) (base : ByteArray)
    (covers : BaseCovers c.source c.log.header c.log.lastCommit (c.snapshot base).size base) :
    (c.snapshot base).Coherent := by
  obtain ⟨size, hdr, ok, ver, _, last, _⟩ := c.valid
  exact ⟨size, hdr, ok, ver, last.1, covers⟩

end Silmaril.Formats.Sqlite.Wal.Wire
