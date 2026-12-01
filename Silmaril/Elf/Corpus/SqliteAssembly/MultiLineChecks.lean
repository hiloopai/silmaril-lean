module

public import Silmaril.X86.Assembly.Body.Notation
public import Silmaril.Elf.Corpus.SqliteLeaves.Defs

/-! Regression tests for the two multi-line `x86body%` / `x86asm%` entry points.

Demonstrates that the list form and the bare-block form produce equal bytes and
listings to each other and to the original single-string form. -/

@[expose] public section

namespace Silmaril.Elf.Corpus.SqliteAssembly.MultiLine

open Silmaril.X86.Assembly.Body

-- ---------------------------------------------------------------------------
-- Form 1: bracketed list of quoted lines
-- ---------------------------------------------------------------------------

/-- `copyAndClear` using a bracketed list; identical bytes to the string form. -/
def copyAndClearList := x86body% ["mov eax, edi", "xor ecx, ecx", "ret"]

example : copyAndClearList.bytes = [0x89, 0xf8, 0x31, 0xc9, 0xc3] := by decide +kernel

example : copyAndClearList.listing.map (fun r => (r.addr, r.size)) = [(0, 2), (2, 2), (4, 1)] :=
  by decide +kernel

/-- `returnOne` using a bracketed list; bytes must equal the SQLite `threadsafe` fixture. -/
def returnOneList := x86body% ["mov eax, imm32 1", "ret"]

theorem returnOneList_bytes : returnOneList.bytes = SqliteLeaves.Entry.threadsafe.code :=
  by decide +kernel

-- Three-instruction body with a hex immediate.
def hexBodyList := x86body% ["mov edx, r15d", "mov eax, imm32 0xffffffff", "ret"]

example : hexBodyList.bytes = [0x44, 0x89, 0xfa, 0xb8, 0xff, 0xff, 0xff, 0xff, 0xc3] :=
  by decide +kernel

-- Blank lines and semicolon comments in elements are silently skipped.
def withComments := x86body% [
  "mov eax, edi",    -- copy arg
  "",                -- blank entry
  "xor ecx, ecx",   -- clear scratch; this is a comment
  "ret"
]

example : withComments.bytes = [0x89, 0xf8, 0x31, 0xc9, 0xc3] := by decide +kernel

-- ---------------------------------------------------------------------------
-- Form 2: bare inline-assembly block (whitespace-separated)
-- ---------------------------------------------------------------------------

/-- `copyAndClear` using the bare block form (all instructions on one line). -/
def copyAndClearAsm := x86asm% { mov eax, edi  xor ecx, ecx  ret }

example : copyAndClearAsm.bytes = [0x89, 0xf8, 0x31, 0xc9, 0xc3] := by decide +kernel

example : copyAndClearAsm.listing.map (fun r => (r.addr, r.size)) = [(0, 2), (2, 2), (4, 1)] :=
  by decide +kernel

/-- `copyAndClear` using the multi-line bare block form. -/
def copyAndClearAsmML := x86asm% {
  mov eax, edi
  xor ecx, ecx
  ret
}

example : copyAndClearAsmML.bytes = [0x89, 0xf8, 0x31, 0xc9, 0xc3] := by decide +kernel

/-- `returnOne` using the bare block form; bytes equal the SQLite fixture. -/
def returnOneAsm := x86asm% { mov eax, imm32 1  ret }

theorem returnOneAsm_bytes : returnOneAsm.bytes = SqliteLeaves.Entry.threadsafe.code :=
  by decide +kernel

-- Negative immediate (Form 2).
def negImmAsm := x86asm% { mov eax, imm32 - 1  ret }

example : negImmAsm.bytes = [0xb8, 0xff, 0xff, 0xff, 0xff, 0xc3] := by decide +kernel

-- Hex immediate (Form 2).
def hexBodyAsm := x86asm% { mov edx, r15d  mov eax, imm32 0xffffffff  ret }

example : hexBodyAsm.bytes = [0x44, 0x89, 0xfa, 0xb8, 0xff, 0xff, 0xff, 0xff, 0xc3] :=
  by decide +kernel

-- ---------------------------------------------------------------------------
-- Equal-bytes cross-form check: all three forms agree
-- ---------------------------------------------------------------------------

/-- The original string form, list form and bare form all encode to equal bytes. -/
theorem crossForm_eq :
    (x86body% "mov eax, edi\nxor ecx, ecx\nret").bytes =
    copyAndClearList.bytes ∧
    copyAndClearList.bytes = copyAndClearAsm.bytes := by
  decide +kernel

-- ---------------------------------------------------------------------------
-- Negative tests: list form
-- Parse errors are reported at the offending string literal.
-- Profile errors are reported at the bracket syntax.
-- ---------------------------------------------------------------------------

-- Missing comma: error at the offending string.
/-- error: x86 body: expected two operands separated by a comma -/
#guard_msgs in
example := x86body% ["xor ecx, ecx", "mov eax edi", "ret"]

-- Unsupported instruction: profile error on joined string.
/-- error: x86 body: instruction 2: outside the register body subset (jmp short 0) -/
#guard_msgs in
example := x86body% ["xor ecx, ecx", "jmp short 0", "ret"]

-- Out-of-range immediate: error at the offending string.
/-- error: x86 body: line 1: integer 4294967296 is outside the 32-bit range -/
#guard_msgs in
example := x86body% ["mov eax, imm32 4294967296", "ret"]

-- Missing final ret: profile error at instruction 2 (after the xor).
/-- error: x86 body: instruction 2: expected final ret -/
#guard_msgs in
example := x86body% ["xor eax, eax"]

-- ret not at end: profile error at instruction 1.
/-- error: x86 body: instruction 1: ret must end the body -/
#guard_msgs in
example := x86body% ["ret", "ret"]

-- ---------------------------------------------------------------------------
-- Negative tests: bare form
-- Operand-shape mismatches are Lean parse errors (before the macro runs).
-- Profile violations are macro errors reported at the x86asm% keyword.
-- ---------------------------------------------------------------------------

-- Profile violation: `mov rbx, rax` uses a 64-bit move outside the profile.
/-- error: x86 body: instruction 1: outside the register body subset (mov rbx, rax) -/
#guard_msgs in
example := x86asm% { mov rbx, rax  ret }

-- Missing final ret (empty block).
/-- error: x86 body: instruction 1: expected final ret -/
#guard_msgs in
example := x86asm% {}

-- ret not at end.
/-- error: x86 body: instruction 1: ret must end the body -/
#guard_msgs in
example := x86asm% { ret  ret }

end Silmaril.Elf.Corpus.SqliteAssembly.MultiLine
