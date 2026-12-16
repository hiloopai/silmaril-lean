module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.Futex.Word
public import Silmaril.Machine.MemInterface.V2.Sail.RA.Defs

/-! # Separating ordinary byte ranges from the shared synchronization words -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace

open V2.X86

/-- Ordinary data excludes all four bytes of every reserved word. -/
def Data (words : Sail.Futex.Addr → Prop) (x : Nat) : Prop :=
  ∀ a, words a → ¬ RA.InSpan a.val 4 x

/-- Static discipline on possible offers, including the racing request.
Specialize `allowed` to the extra vocabulary's use of word addresses. -/
structure Reservation {A : Interface.{0, 0}} {T Q : Type}
    (words : Sail.Futex.Addr → Prop) (allowed : A.Cmd → Prop)
    (P : Control.Program (Extension.sum x86Interface A) T Q) : Prop where
  data : ∀ {q t c r q' e}, P.issue q t (.inl c) r q' → Control.Observes t c r e →
    ∀ x, RaceUB.Covers e x → Data words x
  word : ∀ {q t c r q'}, P.issue q t (.inr c) r q' → allowed c

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionRace
