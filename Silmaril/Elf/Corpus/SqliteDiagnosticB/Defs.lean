module

public import Silmaril.Elf.Corpus.SqliteDiagnosticB.Slices

/-! # Contracts for the SQLite 3.54.1 diagnostic Batch B leaves -/

@[expose] public section

namespace Silmaril.Elf.Corpus.SqliteDiagnosticB

open Silmaril.X86
open Silmaril.X86.PureLeaf (FunctionObject EntryMapped CallReady finishRegisters)
open Silmaril.X86.PureLeaf.CFG (FirstReturn Preserved)

/-- Normalize the branch and conditional moves to the same low-register computation. -/
def absEval (x : BitVec 32) : BitVec 32 :=
  if x.msb then if x = 0x80000000#32 then 0x7fffffff#32 else -x else x

/-- Saturating absolute value in the signed C domain, encoded in EAX. -/
def abs32 (x : BitVec 32) : BitVec 32 :=
  let value := x.toInt
  BitVec.ofInt 32 (if 0 ≤ value then value
    else if value = -2147483648 then 2147483647 else -value)

/-- The source precondition for the ASCII build. -/
def isHex (x : BitVec 32) : Prop :=
  (0x30#32 ≤ x ∧ x ≤ 0x39#32) ∨
  (0x41#32 ≤ x ∧ x ≤ 0x46#32) ∨ (0x61#32 ≤ x ∧ x ≤ 0x66#32)

/-- The numeric value of an ASCII hex digit, on the domain isHex. -/
def hexDigit (x : BitVec 32) : BitVec 8 :=
  if x ≤ 0x39#32 then x.setWidth 8 - 0x30#8
  else if x ≤ 0x46#32 then x.setWidth 8 - 0x37#8
  else x.setWidth 8 - 0x57#8

/-- Both bodies select the same correction by bit 6 and observe only AL. -/
def hexEval (x : BitVec 32) : BitVec 8 :=
  ((x + (if x.getLsbD 6 then 9#32 else 0#32)) &&& 15#32).setWidth 8

/-- The observed quotient uses bits 12 through 43 of the adjusted sum. -/
def walEval (x : BitVec 32) : BitVec 32 :=
  (((x + 4096#32).setWidth 44 - 4063#44) >>> 12).setWidth 32

/-- The LP64 C calculation uses unsigned addition at u32 width, subtraction
at size_t width, unsigned division, and the target conversion to int. -/
def framePage (x : BitVec 32) : BitVec 32 :=
  let added := (x.toNat + 4096) % 2^32
  let adjusted := (2^64 + added - 4062 - 1) % 2^64
  BitVec.ofNat 32 (adjusted / 4096)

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
