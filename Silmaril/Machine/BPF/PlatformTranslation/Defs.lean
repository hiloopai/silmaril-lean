module

public import Silmaril.Machine.BPF.PlatformTranslation.Host

@[expose] public section
namespace Silmaril.Machine.BPF.PlatformTranslation
open ISA (Imm)
open Translation (mov)
variable {H K : Type}

abbrev Symbolic := ISA.Extended.Insn Unit Empty

def prologue : List Symbolic := Translation.prologue.map .core

/-- All non-packet instructions use the existing core lowering, with
distances measured in the new layout. -/
def lower (pc : Nat) (d : Nat → Nat) : ISA.Classic.Insn → List Symbolic
  | .loadAbs size k =>
    [.core (mov 1 (.imm k)), .core (mov 2 (.imm (Read.absolute size).tag)),
     .core (mov 3 (.reg 0)), .core (mov 4 (.reg 7)), .core (mov 5 (.imm (.ofNat 32 pc))),
     .helper ()]
  | .loadInd size k =>
    [.core (mov 1 (.imm k)), .core (.alu .w32 .add 1 (.reg 7)),
     .core (mov 2 (.imm (Read.packet size).tag)), .helper ()]
  | .loadMsh k =>
    [.core (mov 8 (.reg 0)), .core (mov 1 (.imm k)), .core (mov 2 (.imm (Read.packet .b).tag)),
     .helper (), .core (.alu .w32 .and 0 (.imm 15)), .core (.alu .w32 .lsh 0 (.imm 2)),
     .core (mov 7 (.reg 0)), .core (mov 0 (.reg 8))]
  | i => (Translation.lower d i).map .core

abbrev Blocks := List (List Symbolic)

def span (bs : Blocks) (n : Nat) : Nat := ((bs.take n).map List.length).sum

def blocks (pc : Nat) : List ISA.Classic.Insn → Blocks
  | [] => []
  | i :: is =>
    let tail := blocks (pc + 1) is
    lower pc (span tail) i :: tail

def label (p : List ISA.Classic.Insn) (pc : Nat) : Nat :=
  prologue.length + span (blocks 0 p) pc

def emit (p : List ISA.Classic.Insn) : List Symbolic :=
  prologue ++ (blocks 0 p).flatten

def budget (n : Nat) : Nat := 3 + 8 * n

/-- The only gate is the classic verifier. -/
def compile (p : List ISA.Classic.Insn) : Option (List Symbolic) :=
  if Classic.verify p.toArray then some (emit p) else none

def bindReader (reader : H) (q : List Symbolic) : List (ISA.Extended.Insn H K) :=
  q.map (ISA.Extended.Insn.map (fun _ => reader) Empty.elim)

def features : ISA.Extended.Features := { ISA.Extended.Features.disabled with helpers := true }

/-- Accept Linux's loose classic records and serialize strict target
records with a caller-supplied relocation for the symbolic reader. -/
def compileBytes (src dst : ISA.Endian) (reader : Imm) (bs : List ISA.Byte) :
    Option (List ISA.Byte) := do
  let p ← Classic.checkBytes src bs
  return ISA.Extended.toBytes dst (bindReader reader (emit p.toList))

end Silmaril.Machine.BPF.PlatformTranslation
