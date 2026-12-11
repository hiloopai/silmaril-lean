module

public import Silmaril.Formats.Sqlite.Wal.Wire.Defs
public import Silmaril.Prelude.Recognizer.Defs

/-! # Detached WALs ending exactly at a commit frame -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.Wal.Wire

/-- Require a real commit at physical EOF. A header alone does not qualify. -/
def Committed (b : ByteArray) (l : Log) : Prop :=
  Whole b l ∧ 0 < l.validFrames ∧ IsCommit b l.header l.validFrames

/-- Reuse the recovered summary. No second checksum or frame scan. -/
def recognizeCommitted? (maxBytes : Nat) (b : ByteArray) : Option Log :=
  (recognizeWhole? maxBytes b).filter fun l =>
    0 < l.validFrames && l.lastCommit == l.validFrames

def wholeProfile : Recognizer.Profile Valid := ⟨Whole, fun _ _ h => h.1⟩

def committedProfile : Recognizer.Profile Valid := ⟨Committed, fun _ _ h => h.1.1⟩

end Silmaril.Formats.Sqlite.Wal.Wire
