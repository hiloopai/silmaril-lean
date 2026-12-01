module

public import Silmaril.X86.Assembly.Body.Notation
public import Silmaril.Elf.Corpus.SqliteLeaves.Defs
public import Silmaril.Elf.LeafBundle.Defs

/-! Regression tests for the two multi-line `x86body%` / `x86asm%` entry points.

Demonstrates that the list form and the bare-block form produce equal bytes and
listings to each other and to the original single-string form from #6661.

Also shows that an `x86asm%` / `x86body%` literal feeds directly into
`Literal.functionObject` and the existing leaf checker without any bridge code.
-/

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

-- Blank lines and semicolon comments in elements are silently skipped (same as
-- the single-string form).
def withComments := x86body% [
  "mov eax, edi",    -- copy arg
  "",                -- blank entry is silently skipped
  "xor ecx, ecx",   -- clear scratch; text after semicolon is ignored
  "ret"
]

example : withComments.bytes = [0x89, 0xf8, 0x31, 0xc9, 0xc3] := by decide +kernel

-- ---------------------------------------------------------------------------
-- Form 2: bare inline-assembly block (whitespace-separated)
--
-- Newlines and spaces are both valid instruction separators; the `{...}`
-- delimiter is not indentation-sensitive.  Adjacent instructions on one
-- line and multi-line blocks are both accepted.
-- ---------------------------------------------------------------------------

/-- Instructions inline on one line (spaces, no newlines).
Adjacent instructions are separated by whitespace; no explicit separator needed. -/
def copyAndClearAsm := x86asm% { mov eax, edi  xor ecx, ecx  ret }

example : copyAndClearAsm.bytes = [0x89, 0xf8, 0x31, 0xc9, 0xc3] := by decide +kernel

example : copyAndClearAsm.listing.map (fun r => (r.addr, r.size)) = [(0, 2), (2, 2), (4, 1)] :=
  by decide +kernel

/-- Instructions on separate lines (the natural multi-line form). -/
def copyAndClearAsmML := x86asm% {
  mov eax, edi
  xor ecx, ecx
  ret
}

-- Equal bytes whether instructions are separated by newlines or spaces.
example : copyAndClearAsm.bytes = copyAndClearAsmML.bytes := by decide +kernel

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

/-- All three forms — single-string, list, bare-block — encode to equal bytes. -/
theorem crossForm_eq :
    (x86body% "mov eax, edi\nxor ecx, ecx\nret").bytes =
    copyAndClearList.bytes ∧
    copyAndClearList.bytes = copyAndClearAsm.bytes := by
  decide +kernel

-- ---------------------------------------------------------------------------
-- Composability: the new entry points feed the existing leaf-checker API
-- without any bridge code.
--
-- `Literal.functionObject` is the same adapter from #6661.  The bare-block
-- form produces an identical `Literal`; it plugs in everywhere the
-- single-string form does.  (#6753 may add a richer block builder; this
-- example uses only the existing pure-leaf checker interface.)
-- ---------------------------------------------------------------------------

def returnOneAsmBody : LeafBundle.Body .registers := .straight [.move32 .eax 1]

/-- The bare-block literal passes the existing register-body checker directly. -/
theorem returnOneAsm_checked :
    LeafBundle.checkRegisterBody returnOneAsm.functionObject returnOneAsmBody = true :=
  by decide +kernel

-- ---------------------------------------------------------------------------
-- Negative tests: list form
--
-- Parse errors from individual lines are reported at the offending string
-- literal.  Unlike the single-string form, there is no "line N:" prefix
-- because each element is checked via `parseLine` (not the full `parse`).
-- Profile errors carry the instruction index from `checkProfile`.
-- ---------------------------------------------------------------------------

-- Missing comma: error at the offending element (no "line N:" prefix).
/-- error: x86 body: expected two operands separated by a comma -/
#guard_msgs in
example := x86body% ["xor ecx, ecx", "mov eax edi", "ret"]

-- Unsupported instruction: profile error (jmp parses, fails profile check).
/-- error: x86 body: instruction 2: outside the register body subset (jmp short 0) -/
#guard_msgs in
example := x86body% ["xor ecx, ecx", "jmp short 0", "ret"]

-- Out-of-range immediate: error at the offending element (no "line N:" prefix).
/-- error: x86 body: integer 4294967296 is outside the 32-bit range -/
#guard_msgs in
example := x86body% ["mov eax, imm32 4294967296", "ret"]

-- Missing final ret: profile error (instruction 2 because xor is instruction 1).
/-- error: x86 body: instruction 2: expected final ret -/
#guard_msgs in
example := x86body% ["xor eax, eax"]

-- ret not at end.
/-- error: x86 body: instruction 1: ret must end the body -/
#guard_msgs in
example := x86body% ["ret", "ret"]

-- ---------------------------------------------------------------------------
-- Negative tests: bare form
--
-- A bad operand shape (missing comma, unrecognised token count) is a Lean
-- parser error that fires before the macro runs — the `x86BodyLine` grammar
-- rejects it.  Profile violations become macro errors at the x86asm% keyword.
-- ---------------------------------------------------------------------------

-- Profile violation: 64-bit move is outside the 32-bit register-body subset.
/-- error: x86 body: instruction 1: outside the register body subset (mov rbx, rax) -/
#guard_msgs in
example := x86asm% { mov rbx, rax  ret }

-- Missing final ret (empty block → loop starts at index 1 on empty list).
/-- error: x86 body: instruction 1: expected final ret -/
#guard_msgs in
example := x86asm% {}

-- ret not at end.
/-- error: x86 body: instruction 1: ret must end the body -/
#guard_msgs in
example := x86asm% { ret  ret }

end Silmaril.Elf.Corpus.SqliteAssembly.MultiLine
