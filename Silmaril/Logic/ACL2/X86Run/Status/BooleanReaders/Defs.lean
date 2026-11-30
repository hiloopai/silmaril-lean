module

public import Silmaril.Logic.ACL2.X86Run.Status.AppView.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.BooleanReaders

open Standard

def enablePeripheralsName : Name := ⟨"X86ISA", "ENABLE-PERIPHERALS"⟩
def handleExceptionsName : Name := ⟨"X86ISA", "HANDLE-EXCEPTIONS"⟩

def enablePeripherals (state : Object) : Object :=
  persistentRead (.symbol ((Symbol.ofName? ⟨"KEYWORD", "ENABLE-PERIPHERALS"⟩).get (by decide))) .nil state

def handleExceptions (state : Object) : Object :=
  persistentRead (.symbol ((Symbol.ofName? ⟨"KEYWORD", "HANDLE-EXCEPTIONS"⟩).get (by decide))) .nil state

end Silmaril.Logic.ACL2.X86Run.Status.BooleanReaders
