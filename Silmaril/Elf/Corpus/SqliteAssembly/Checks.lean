module

public import Silmaril.X86.Assembly.Body.Notation
public import Silmaril.Elf.Corpus.SqliteLeaves.Defs
public import Silmaril.Elf.LeafBundle.Defs

/-! Examples and regressions for assembly authored independently of any ELF. -/

@[expose] public section

namespace Silmaril.Elf.Corpus.SqliteAssembly

open Silmaril.X86.Assembly.Body

def copyAndClear := x86body% "mov eax, edi\nxor ecx, ecx\nret"

example : copyAndClear.bytes = [0x89, 0xf8, 0x31, 0xc9, 0xc3] := by decide +kernel

example : copyAndClear.listing.map (fun row => (row.addr, row.size)) = [(0, 2), (2, 2), (4, 1)] :=
  by decide +kernel

/--
info: Source
mov eax, edi
xor ecx, ecx
ret

Offset | Bytes | Decoded
+0 | 89 f8 | mov eax, edi
+2 | 31 c9 | xor ecx, ecx
+4 | c3 | ret
-/
#guard_msgs in
#eval IO.println copyAndClear.report

def returnOne := x86body% "mov eax, imm32 1\nret"

theorem returnOne_bytes : returnOne.bytes = SqliteLeaves.Entry.threadsafe.code := by decide +kernel

def returnOneBody : LeafBundle.Body .registers := .straight [.move32 .eax 1]

theorem returnOne_checked :
    LeafBundle.checkRegisterBody returnOne.functionObject returnOneBody = true := by decide +kernel

/-- error: x86 body: line 2: expected two operands separated by a comma -/
#guard_msgs in
example := x86body% "xor ecx, ecx\nmov eax edi\nret"

/-- error: x86 body: instruction 2: outside the register body subset (jmp short 0) -/
#guard_msgs in
example := x86body% "xor ecx, ecx\njmp short 0\nret"

/-- error: x86 body: line 1: integer 4294967296 is outside the 32-bit range -/
#guard_msgs in
example := x86body% "mov eax, imm32 4294967296\nret"

example : validate "mov eax, imm32 -2147483648\nret" = .ok () := by rfl

example : (x86body% "mov edx, r15d\nmov eax, imm32 0xffffffff\nret").bytes =
    [0x44, 0x89, 0xfa, 0xb8, 0xff, 0xff, 0xff, 0xff, 0xc3] := by decide +kernel

/-- error: x86 body: instruction 2: expected final ret -/
#guard_msgs in
example := x86body% "xor eax, eax"

/-- error: x86 body: instruction 1: ret must end the body -/
#guard_msgs in
example := x86body% "ret\nret"

-- This byte string still decodes completely, but it returns 2 rather than 1.
example : ¬RoundTrips returnOne.instructions [0xb8, 2, 0, 0, 0, 0xc3] := by decide +kernel

-- A valid canonical prefix with an extra instruction also fails the whole-body check.
example : ¬RoundTrips returnOne.instructions (returnOne.bytes ++ [0xc3]) := by decide +kernel

end Silmaril.Elf.Corpus.SqliteAssembly
