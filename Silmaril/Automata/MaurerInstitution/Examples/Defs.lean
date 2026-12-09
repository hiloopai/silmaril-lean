module

public import Silmaril.Automata.MaurerInstitution.Reasoning.Thms
public import Silmaril.Semantics.MaurerExamples.Bit.Thms

/-! A symbolic interface to a one-bit memory. -/

@[expose] public section

namespace Silmaril.Automata.MaurerInstitution.Examples

open CategoryTheory Silmaril.Semantics Silmaril.Semantics.MaurerExamples

abbrev bitSig : Sig := ⟨⟨Bool, Bool⟩, Bool⟩

def holds (b : Bool) (s : Bit.State) : Prop := s = Bit.state b

/-- Two buttons perform the same flip. Boolean predicate names specify
the required cell contents, and Boolean state names denote concrete memories. -/
def buttons : bitSig ⟶ sigOf Bit.State Bit.Action :=
  ⟨⟨Bit.state, fun _ => .flip⟩, holds⟩

noncomputable def panel : Model Bool bitSig := (machine Bit.machine).reduct buttons

def roundTrip : Sen Bool bitSig := .exact false [false, true] [true, false] false

/-- Operations are undefined when the bit is already set. -/
def guarded : MaurerUB.Machine :=
  (MaurerUB.Machine.total Bit.machine).withStep
    (fun op (s : Bit.State) => if s.val () then none else some (Bit.computer.step op s))

noncomputable def guardedPanel : Model Bool bitSig := (partialMachine guarded).reduct buttons

end Silmaril.Automata.MaurerInstitution.Examples
