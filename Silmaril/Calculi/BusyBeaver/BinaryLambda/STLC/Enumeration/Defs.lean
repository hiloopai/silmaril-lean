module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.STLC.Decidability.Defs

/-! # Exact-size enumeration of simply typable BLC codes -/

@[expose] public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.STLC

/-- Enumerate the binary words of length `size` with `false` before `true`. -/
def wordsOfSize : Nat → List (List Bool)
  | 0 => [[]]
  | size + 1 =>
      let shorter := wordsOfSize size
      shorter.map (false :: ·) ++ shorter.map (true :: ·)

/-- The words of the specified size that decode to a term accepted by `accept`. -/
def enumerateCodes (size : Nat) (accept : Term → Bool) : List (List Bool) :=
  (wordsOfSize size).filter fun bits => (decode bits).any accept

/-- Exact-size simply typable codes, including those with free indices. -/
abbrev typableCodes (size : Nat) := enumerateCodes size isTypable

/-- Exact-size codes of terms typable in the empty context. -/
abbrev closedTypableCodes (size : Nat) := enumerateCodes size isClosedTypable

end Silmaril.Calculi.BusyBeaver.BinaryLambda.STLC
