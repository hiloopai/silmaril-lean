module

public import Silmaril.Computability.BusyBeaver.Beeping.Catalogue.Defs
public import Silmaril.Computability.CollatzTM.Sequential.Defs

@[expose] public section

namespace Silmaril.Computability.BusyBeaver.BeepingCatalogue.Examples

/-- The sequential Collatz machine observes a signal on leaving its designated state. -/
def collatz : Point := blank CollatzTM.Sequential.beeping

/-- A live machine that moves right forever and stays in state `true` after its first step. -/
def drift : Machine Bool Unit := ⟨fun _ _ => some ⟨(), .right, true⟩⟩

def driftFromFalse : BeepingMachine Bool Unit := ⟨drift, false⟩

def driftFromTrue : BeepingMachine Bool Unit := ⟨drift, true⟩

def driftNext (c : Config Bool Unit) : Config Bool Unit :=
  ⟨true, c.head + 1, (c.tape.write ()).move .right⟩

def driftStart : Config Bool Unit := Machine.initial

def driftOne : Config Bool Unit := driftNext driftStart

def driftTwo : Config Bool Unit := driftNext driftOne

def firstOnly : Point := native driftFromFalse driftStart

def never : Point := native driftFromFalse driftOne

def perpetual : Point := native driftFromTrue driftStart

def perpetualOne : Point := native driftFromTrue driftOne

def perpetualTwo : Point := native driftFromTrue driftTwo

end Silmaril.Computability.BusyBeaver.BeepingCatalogue.Examples
