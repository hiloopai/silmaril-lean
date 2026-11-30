module

public import Silmaril.Elf.Corpus.SqliteDiagnosticB.Slices

/-! # Contracts for the SQLite 3.54.1 diagnostic Batch B leaves -/

@[expose] public section

namespace Silmaril.Elf.Corpus.SqliteDiagnosticB

open Silmaril.X86
open Silmaril.X86.PureLeaf (FunctionObject EntryMapped CallReady finishRegisters)
open Silmaril.X86.PureLeaf.CFG (FirstReturn Preserved)

/-- Model the saturating absolute value of a signed 32-bit input. -/
def abs32 (x : BitVec 32) : BitVec 32 :=
  if x.msb then if x = 0x80000000#32 then 0x7fffffff#32 else -x else x

/-- The source precondition for the ASCII build. -/
def isHex (x : BitVec 32) : Prop :=
  (0x30#32 ≤ x ∧ x ≤ 0x39#32) ∨
  (0x41#32 ≤ x ∧ x ≤ 0x46#32) ∨ (0x61#32 ≤ x ∧ x ≤ 0x66#32)

/-- The numeric value of an ASCII hex digit, on the domain isHex. -/
def hexDigit (x : BitVec 32) : BitVec 8 :=
  if x ≤ 0x39#32 then x.setWidth 8 - 0x30#8
  else if x ≤ 0x46#32 then x.setWidth 8 - 0x37#8
  else x.setWidth 8 - 0x57#8

/-- In the pinned LP64 C profile the addition to the u32 frame wraps
before subtracting 4062 and 1 at size_t width. The returned int is EAX. -/
def framePage (x : BitVec 32) : BitVec 32 :=
  (((x + 4096#32).setWidth 64 - 4062#64 - 1#64) >>> 12).setWidth 32

/-- The trace ends with a read of the entry stack slot. The final state
has the initial memory, return PC, and RSP advanced by eight. -/
def Correct {n : Nat} (f : FunctionObject) (domain : BitVec 32 → Prop)
    (spec : BitVec 32 → BitVec n) (bound : Nat) : Prop :=
  ∀ {bias m exit}, EntryMapped f bias m → CallReady m exit →
    domain ((m.core.read .rdi).setWidth 32) →
    ∃ steps s, steps + 1 ≤ bound ∧ Preserved m.core s ∧
      (s.read .rax).setWidth n = spec ((m.core.read .rdi).setWidth 32) ∧
      FirstReturn exit (m.core.read .rsp).toNat steps m (finishRegisters m exit s)

end Silmaril.Elf.Corpus.SqliteDiagnosticB
