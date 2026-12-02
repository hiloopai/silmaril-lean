module

public import Silmaril.Logic.ACL2.X86Run.Status.Peripherals.Defs
public import Silmaril.Logic.ACL2.X86Run.Status.PeripheralTTY.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.Peripherals

open Standard Translated

def translatedBuffers : PeripheralClock.TTY :=
  ⟨fun state => PeripheralTTY.eval PeripheralTTY.Source.readFormals PeripheralTTY.Source.read
      (by decide) (fun _ => state),
   fun byte state => PeripheralTTY.eval PeripheralTTY.Source.writeFormals PeripheralTTY.Source.write
      (by decide) ![byte, state]⟩

def stateName : Name := ⟨"X86ISA", "X86"⟩

/-- Project the body of the single-state lambda applied to the clock result
in the pinned translation. The returned body has just that state in scope. -/
def continuation? : Option Raw := do
  let .lambda _ (.ite _ _ timestamp) _ := PeripheralWrite.Source.peripherals | none
  let .lambda _ store _ := timestamp | none
  let .lambda _ physical _ := store | none
  let .lambda _ readClock _ := physical | none
  let .lambda _ applyClock _ := readClock | none
  let .lambda [state] body (.cons _ .nil) := applyClock | none
  if state = stateName then some body else none

def continuation : Raw := continuation?.get (by decide)

def continuationOperations : List (Name × AppView.Operation) :=
  [AppView.binary ⟨"X86ISA", "MEMI"⟩ PeripheralClock.readByte,
   (PeripheralWrite.Source.byteName, ⟨3, fun args => PeripheralWrite.byte (args 0) (args 1) (args 2)⟩),
   AppView.unary PeripheralTTY.Source.readName PeripheralTTY.read,
   AppView.binary PeripheralTTY.Source.writeName PeripheralTTY.write,
   AppView.binary ⟨"ACL2", "MV-NTH"⟩ Object.mvNth,
   AppView.unary ⟨"COMMON-LISP", "NOT"⟩ Object.logicalNot]

def evalContinuation (state : Object) : Object :=
  ((lower (AppView.signatureOf continuationOperations) [stateName] continuation).get (by decide)).eval
    (AppView.interpretationOf continuationOperations) (fun _ => state)

end Silmaril.Logic.ACL2.X86Run.Status.Peripherals
