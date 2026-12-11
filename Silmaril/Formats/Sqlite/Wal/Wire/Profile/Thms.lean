module

public import Silmaril.Formats.Sqlite.Wal.Wire.Profile.Defs
public import Silmaril.Formats.Sqlite.Wal.Wire.Thms
public import Silmaril.Prelude.Recognizer.Thms
import Silmaril.Proofs.Formats.Sqlite.Wal.Wire.Profile.Committed

/-! # Bounded WAL recognizers under the same valid-prefix envelope -/

public section
namespace Silmaril.Formats.Sqlite.Wal.Wire

theorem recognizeCommitted?_iff (maxBytes : Nat) (b : ByteArray) (l : Log) :
    recognizeCommitted? maxBytes b = some l ↔ b.size ≤ maxBytes ∧ Committed b l :=
  Silmaril.Proofs.Formats.Sqlite.Wal.Wire.Profile.recognize_committed_iff maxBytes b l

theorem committedProfile_le_wholeProfile : committedProfile ≤ wholeProfile :=
  fun _ _ h => h.1

theorem functionalOn (domain : ByteArray → Prop) : Recognizer.FunctionalOn domain Valid :=
  fun _ _ _ _ v w => v.unique w

theorem recognize?_graph (n : Nat) :
    Recognizer.graph (recognize? n) = Recognizer.restrict (fun b => b.size ≤ n) Valid := by
  funext b l; exact propext (recognize?_iff n b l)

theorem recognizeWhole?_graph (n : Nat) :
    Recognizer.graph (recognizeWhole? n) = (wholeProfile.restrict (fun b => b.size ≤ n)).val := by
  funext b l; exact propext (recognizeWhole?_iff n b l)

theorem recognizeCommitted?_graph (n : Nat) :
    Recognizer.graph (recognizeCommitted? n) = (committedProfile.restrict (fun b => b.size ≤ n)).val := by
  funext b l; exact propext (recognizeCommitted?_iff n b l)

end Silmaril.Formats.Sqlite.Wal.Wire
