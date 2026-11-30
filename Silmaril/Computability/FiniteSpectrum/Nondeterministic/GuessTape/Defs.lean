module

public import Cslib.Computability.Machines.Turing.MultiTape.Nondeterministic

/-!
# A CSLib tape implementation of the binary write loop

The input has one clock cell per bit to write. Its symbols are ignored. One transition writes
the chosen bit to the work tape, moves its head left, and advances the clock. The first blank
in the clock halts the machine. The work head then sits just left of the resulting bit bank.
-/

@[expose] public section

namespace Silmaril.Computability.FiniteSpectrum.Nondeterministic.GuessTape

open Turing

/-- Write a bit and advance the two heads. -/
def write (bit : Bool) : Action 1 Bool Unit :=
  ⟨.pos, fun _ => (some (some bit), .neg), none, some ()⟩

/-- Halt with the heads and tapes unchanged. -/
def stop : Action 1 Bool Unit :=
  ⟨0, fun _ => (none, 0), none, none⟩

/-- A single running state, one work tape, and two possible writes per clock cell. -/
def machine : MultiTapeNTM 1 Bool Unit where
  q₀ := ()
  Tr _ clock _ action :=
    match clock with
    | none => action = stop
    | some _ => ∃ bit, action = write bit

/-- Work tape contents after writing the suffix. For a nonempty suffix its last bit sits at
address zero and its first bit is immediately to the right of the work head. -/
def bank : List Bool → Int → Option Bool
  | [] => fun _ => none
  | bit :: suffix => Function.update (bank suffix) (- (suffix.length : Int)) (some bit)

/-- Configuration with the clock and work heads advanced once for each written bit. -/
def configuration (clock suffix : List Bool) (state : Option Unit)
    (h : suffix.length ≤ clock.length) : Cfg 1 Bool Unit clock :=
  ⟨state, ⟨suffix.length + 1, by omega⟩, fun _ => bank suffix,
    fun _ => - (suffix.length : Int), []⟩

end Silmaril.Computability.FiniteSpectrum.Nondeterministic.GuessTape
