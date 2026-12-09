module

public import Silmaril.Logic.ACL2.X86Run.Status.AppView.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.Rip

open Standard

def readName : Name := ⟨"X86ISA", "RIP"⟩

def field : Object :=
  .symbol ((Symbol.ofName? ⟨"KEYWORD", "RIP"⟩).get (by decide))

def read (state : Object) : Object := persistentRead field .nil state

end Silmaril.Logic.ACL2.X86Run.Status.Rip
