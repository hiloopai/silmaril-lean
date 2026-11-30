module

public import Silmaril.Logic.ACL2.X86Run.Status.AppView.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.BooleanReaders

open Standard

def enablePeripheralsName : Name := ⟨"X86ISA", "ENABLE-PERIPHERALS"⟩
def handleExceptionsName : Name := ⟨"X86ISA", "HANDLE-EXCEPTIONS"⟩
def inhibitInterruptsName : Name := ⟨"X86ISA", "INHIBIT-INTERRUPTS-ONE-INSTRUCTION"⟩

def enablePeripherals (state : Object) : Object :=
  persistentRead (.symbol ((Symbol.ofName? ⟨"KEYWORD", "ENABLE-PERIPHERALS"⟩).get (by decide))) .nil state

def handleExceptions (state : Object) : Object :=
  persistentRead (.symbol ((Symbol.ofName? ⟨"KEYWORD", "HANDLE-EXCEPTIONS"⟩).get (by decide))) .nil state

def inhibitInterruptsKey : Object :=
  .symbol ((Symbol.ofName? ⟨"KEYWORD", "INHIBIT-INTERRUPTS-ONE-INSTRUCTION"⟩).get (by decide))

def inhibitInterrupts (state : Object) : Object := persistentRead inhibitInterruptsKey .nil state

end Silmaril.Logic.ACL2.X86Run.Status.BooleanReaders
