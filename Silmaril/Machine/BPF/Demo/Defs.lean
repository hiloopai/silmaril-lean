module

public import Silmaril.Machine.BPF.Translation.Defs
public import Silmaril.Machine.BPF.Safety.Defs

/-! A socket filter for a two-byte tag at the start of a flat packet. -/

@[expose] public section
namespace Silmaril.Machine.BPF.Demo

/-- Return 64 if the network-order halfword is 0xcafe, otherwise zero. -/
def filter : List ISA.Classic.Insn :=
  [.loadAbs .h 0, .jump .eq (.k 0xcafe) 0 1, .retK 64, .retK 0]

def source : List ISA.Byte := ISA.Classic.toBytes .little filter

def program : List ISA.Extended.Concrete := Translation.emit filter

def target : List ISA.Byte := ISA.Extended.toBytes .big program

def config : Extended.Config := { host := .big, aligned := true }

/-- Decode the target bytes and execute with the translator's register convention. -/
def result (packet : Array ISA.Byte) (fuel : Nat) : Option Extended.Stop :=
  (Extended.runBytes config .linux618 (Translation.features filter) target Extended.noCalls
    fuel (Translation.entry (Translation.flat packet) { shared := () })).reason?

end Silmaril.Machine.BPF.Demo
