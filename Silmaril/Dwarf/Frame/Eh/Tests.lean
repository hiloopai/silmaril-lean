module

import Silmaril.Dwarf.Frame.Leaf.Thms
meta import Silmaril.Dwarf.Frame.Leaf.Defs

/-! # Independent ELF frame bytes, pointer boundaries and full-range checks -/

namespace Silmaril.Dwarf.Frame.EhTests

example : Eh.Relative 0x80000001 0x80000000 1 := (Eh.relative_iff ..).mp rfl
example : Eh.Relative 1 0x7fffffff 0x80000000 := (Eh.relative_iff ..).mp rfl
example : Eh.relative 1 0xfffffffe = none := rfl
example : Eh.relative (2^64 - 1) 1 = none := rfl
example : Eh.relative 100 0 = none := rfl

-- Independent bytes. A zero ID marks the CIE. The backward reference
-- originates at section offset 28 and the PC-relative field at offset 32.
def cie : List UInt8 :=
  [20, 0, 0, 0, 0, 0, 0, 0, 1, 122, 82, 0, 1, 120, 16, 1, 27,
   12, 7, 8, 144, 1, 0, 0]

def fde : List UInt8 :=
  [16, 0, 0, 0, 28, 0, 0, 0, 208, 255, 255, 255, 4, 0, 0, 0, 0, 0, 0, 0]

def src (bs : List UInt8) : Eh.Source :=
  ⟨⟨([255, 254] ++ bs ++ [253]).toArray⟩, 2, bs.length, 4096, true⟩

def site : CallSite := ⟨123, 5, 4080, 16, 1024, [(6, 85)]⟩
def machine : Machine where
  width := .w64
  reg := fun r => if r = 7 then some 1016 else if r = 6 then some 85 else none
  load := fun a => if a = 1016 then some 128 else none

def allStates : List Interval := [⟨4080, 4083, machine⟩, ⟨4083, 4084, machine⟩]

-- Kernel example independent of byte-array evaluation.
def func : Fde :=
  ⟨Eh.common [.cfa (.base 7 8), .column 16 (.offset (-8))], 4080, 4, []⟩
def desc : Description := ⟨24, 0, func, func.compile.toOption.get (by rfl)⟩
def frames : DebugFrame := ⟨[(0, func.cie)], [desc]⟩

theorem linked : frames.Linked := by
  simp [DebugFrame.Linked, frames, desc, func]
  rfl

theorem entire : frames.CorrectRange site 4084 allStates :=
  (frames.checkRange_iff linked ..).mp rfl

example (pc : Nat) (lo : 4080 ≤ pc) (hi : pc < 4084) :
    ∃ i ∈ allStates, i.lo ≤ pc ∧ pc < i.hi ∧ frames.CorrectCall site pc i.machine :=
  entire.at_pc lo hi

example : frames.checkRange site 4084 [] = .error (.boundary 4084 4080) := rfl
example : frames.checkRange site 4084 [⟨4080, 4080, machine⟩] =
    .error (.emptyInterval 4080) := rfl
example : frames.checkRange site 4084 [⟨4080, 4081, machine⟩, ⟨4082, 4084, machine⟩] =
    .error (.boundary 4081 4082) := rfl
example : frames.checkRange site 4084 [⟨4080, 4082, machine⟩, ⟨4081, 4084, machine⟩] =
    .error (.boundary 4082 4081) := rfl

-- Executable byte-array guards do not supply proof terms.
local instance {ε α : Type} [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error e, .error f => e == f
    | _, _ => false

def check (bs : List UInt8) := Eh.validateRange (src bs) site 4084 allStates

#guard check (cie ++ fde) == .ok (.ok ())
#guard check (cie ++ fde ++ [0, 0, 0, 0]) == .ok (.ok ())
#guard check (cie ++ [0, 0, 0, 0] ++ fde) == .error (.trailingBytes 28)
#guard check (cie ++ fde.take 19) == .error (.wire 28 .truncated)
#guard check (cie.set 16 0x9b ++ fde) == .error (.cieHeader 8)
#guard check (cie.set 10 0x50 ++ fde) == .error (.cieHeader 8)
#guard check (cie ++ fde.set 4 29) == .error (.reference 28 29)
#guard check (cie ++ fde.set 4 4) == .error (.reference 28 4)
#guard check (cie ++ fde.set 4 27) == .error (.missingCie 24 1)
#guard check (cie ++ fde.set 15 128) == .error (.range 36)
#guard check (cie ++ fde.set 16 1) == .error (.augmentation 40)
#guard check (cie ++ fde.set 19 0x2e) == .error (.cfi (.unsupportedOpcode 43 0x2e))
#guard check [255, 255, 255, 255] == .error (.recordLength 0 0xffffffff)
#guard Eh.validateRange { src cie with resolved := false } site 4084 allStates == .error .unresolved
#guard Eh.validateRange { src cie with size := 26 } site 4084 allStates == .error .sourceBounds

-- Hide an incorrect CFA at one interior byte, then restore the right
-- offset before the next instruction. Boundary-only testing misses it.
def interior : List UInt8 :=
  (fde.set 0 20).take 17 ++ [0x41, 14, 16, 0x41, 14, 8, 0]

#guard check (cie ++ interior) ==
  .ok (.error (.failed 4081 (.frame (.recovery (.cfaMismatch 1024 1032)))))

-- An explicit undefined column overrides the preserved-register default.
#guard check (cie ++ (fde.take 17 ++ [7, 6, 0])) ==
  .ok (.error (.failed 4080 (.frame (.recovery (.undefinedColumn 6)))))

end Silmaril.Dwarf.Frame.EhTests
