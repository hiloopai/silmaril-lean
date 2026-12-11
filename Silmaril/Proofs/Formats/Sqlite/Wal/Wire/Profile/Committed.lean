module

public import Silmaril.Formats.Sqlite.Wal.Wire.Profile.Defs
import Silmaril.Formats.Sqlite.Wal.Wire.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.Wal.Wire.Profile
open Silmaril.Formats.Sqlite.Wal Silmaril.Formats.Sqlite.Wal.Wire

private theorem endsAtCommit {b : ByteArray} {l : Log} (v : Valid b l)
    (pos : 0 < l.validFrames) : l.lastCommit = l.validFrames ↔ IsCommit b l.header l.validFrames := by
  obtain ⟨_, _, _, _, vp, last, _⟩ := v
  constructor
  · intro eq
    rw [eq] at last
    exact last.1.elim (fun z => by omega) And.right
  · intro nz
    have le := last.2 _ (.inr ⟨vp.1, nz⟩)
    rcases last.1 with z | ⟨pref, _⟩
    · omega
    by_contra ne
    exact vp.2 (pref _ (by omega) (by omega))

theorem recognize_committed_iff (maxBytes : Nat) (b : ByteArray) (l : Log) :
    recognizeCommitted? maxBytes b = some l ↔ b.size ≤ maxBytes ∧ Committed b l := by
  simp only [recognizeCommitted?, Option.filter_eq_some_iff, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, recognizeWhole?_iff, Committed]
  constructor
  · rintro ⟨⟨le, whole⟩, pos, eq⟩
    exact ⟨le, whole, pos, (endsAtCommit whole.1 pos).mp eq⟩
  · rintro ⟨le, whole, pos, nz⟩
    exact ⟨⟨le, whole⟩, pos, (endsAtCommit whole.1 pos).mpr nz⟩

end Silmaril.Proofs.Formats.Sqlite.Wal.Wire.Profile
