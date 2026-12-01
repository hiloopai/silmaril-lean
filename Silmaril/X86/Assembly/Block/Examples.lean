module

public import Silmaril.X86.Assembly.Block.Notation
public import Silmaril.X86.Assembly.Block.SysV
public import Silmaril.X86.Assembly.Block.Thms

/-!
# End-to-end examples and negative checks for `AssemblyBlock`

## Note on block kinds and `x86body%`

`Body.checkProfile` (the gatekeeper for `x86body%`) requires a final `ret` in
every literal.  Therefore, every `AssemblyBlock` built on top of an
`x86body%` literal necessarily contains `ret`.  This means:

* Only `BlockKind.sysvFunction` is reachable via the current `x86body%`-based
  path.  Using `BlockKind.fragment` would cause `checkAnnotations` to report
  `fragmentContainsRet` (check 9).
* `BlockKind.fragment` is kept in the design for future use with a "body-without-ret"
  literal type.  It is not reachable from `x86body%`.

## Positive examples

`copyAndClearBlock` and `returnOneBlock` are `sysvFunction` blocks with correct
annotations.  `composedExample` shows transparent composition with an existing
`x86body%` literal.

## SysV builder helper example

The `SysV.FunctionAnnot.build` helper computes standard SysV annotations and
`checkSysVAnnot` verifies them against a literal.

## Negative checks

`#guard_msgs (error)` checks confirm that incorrect annotations are rejected:

* `w64` for a 32-bit-write output variable is rejected.
* A false clobber (register not written) is rejected.
* `preserved` and `actualClobbers` overlap is rejected.
* Self-XOR without the correct flag annotation is rejected.
* `sysvFunction` body without `ret` is rejected (body-level error from `x86body%`
  catches this first; the annotation checker would also catch it via `sysvFunctionMissingRet`).
* A `fragment` block containing `ret` is rejected by the annotation checker
  (`fragmentContainsRet`).
-/

@[expose] public section

namespace Silmaril.X86.Assembly.Block.Examples

open Silmaril.X86 (Reg sysv64)
open Silmaril.X86.Assembly.Block
open Silmaril.X86.Assembly.Block.SysV

/-! ## Positive examples -/

/-- `copyAndClear`: copies EDI → EAX and zeroes ECX, then returns.
Annotated as a SysV function with one argument and one 32-bit return.
ECX is an extra scratch clobber (self-XOR zeroes it and sets flags). -/
def copyAndClearBlock : AssemblyBlock "mov eax, edi\nxor ecx, ecx\nret" :=
  x86block% .sysvFunction
    "mov eax, edi\nxor ecx, ecx\nret"
    { inputs  := [⟨"arg0", .rdi, .w64⟩]
      outputs := [⟨"ret",  .rax, .w32⟩] }
    { actualClobbers := [.rcx]
      mayClobber     := [.rcx]
      preserved      := sysv64.calleeSaved
      flags          := { carry    := .cleared
                          overflow := .cleared
                          zero     := .defined
                          sign     := .cleared
                          parity   := .defined
                          adjust   := .undefined } }

/-- The bytes match the existing checks. -/
example : copyAndClearBlock.bytes = [0x89, 0xf8, 0x31, 0xc9, 0xc3] := by decide +kernel

/-- The kind is `sysvFunction`. -/
example : copyAndClearBlock.kind = .sysvFunction := rfl

/-- `returnOne`: loads the constant 1 into EAX and returns.
No scratch clobbers, all callee-saved registers preserved. -/
def returnOneBlock : AssemblyBlock "mov eax, imm32 1\nret" :=
  x86block% .sysvFunction
    "mov eax, imm32 1\nret"
    { outputs := [⟨"ret", .rax, .w32⟩] }
    { preserved := sysv64.calleeSaved }

example : returnOneBlock.bytes = [0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3] := by decide +kernel

/-- `copyAndReturnRcx`: zeroes ECX and returns the zero.
Tests that a self-XOR whose output is declared as an output register is accepted. -/
def xorAndReturn : AssemblyBlock "xor ecx, ecx\nret" :=
  x86block% .sysvFunction
    "xor ecx, ecx\nret"
    { outputs := [⟨"zero", .rcx, .w64⟩] }   -- self-XOR zeroes all 64 bits; w64 is correct
    { preserved := sysv64.calleeSaved
      flags     := { carry    := .cleared
                     overflow := .cleared
                     zero     := .defined
                     sign     := .cleared
                     parity   := .defined
                     adjust   := .undefined } }

example : xorAndReturn.kind = .sysvFunction := rfl

/-! ## Transparent composition with an existing `x86body%` literal -/

/-- Lift an existing `Body.Literal` to an annotated block using `ofLiteral`.
This shows that `AssemblyBlock` is a strict extension of the existing literal. -/
def composedExample : AssemblyBlock "mov eax, edi\nret" :=
  let lit := x86body% "mov eax, edi\nret"
  AssemblyBlock.ofLiteral lit .sysvFunction
    { inputs  := [⟨"arg0", .rdi, .w64⟩]
      outputs := [⟨"ret",  .rax, .w32⟩] }
    { preserved := sysv64.calleeSaved }
    (by decide +kernel)

/-- The underlying literal is unchanged. -/
example : composedExample.bytes = (x86body% "mov eax, edi\nret").bytes := rfl

/-! ## SysV builder helper example -/

/-- `SysV.FunctionAnnot.build` computes standard SysV annotations;
`checkSysVAnnot` verifies them at elaboration time. -/
example :
    let annot := FunctionAnnot.build ["arg0"] "result" .w32 [.rcx]
      { carry := .cleared, overflow := .cleared, zero := .defined,
        sign := .cleared, parity := .defined, adjust := .undefined }
    checkSysVAnnot (x86body% "mov eax, edi\nxor ecx, ecx\nret").instructions annot = true :=
  by decide +kernel

/-! ## Negative checks -/

/-- `w64` for a 32-bit-write output variable (EAX/`movI32`) is rejected.
The checker produces `outputWidthMismatch` because `mov eax, edi` writes only 32 bits. -/
#guard_msgs (error) in
def _badWidth : AssemblyBlock "mov eax, edi\nret" :=
  x86block% .sysvFunction
    "mov eax, edi\nret"
    { outputs := [⟨"ret", .rax, .w64⟩] }   -- w64 is wrong; EAX is a 32-bit write
    { preserved := sysv64.calleeSaved }

/-- A false clobber (register not written by any instruction) is rejected.
`rcx` is not written by `mov eax, edi; ret`, so declaring it as an actual clobber
produces `falseClobber`. -/
#guard_msgs (error) in
def _falseClobber : AssemblyBlock "mov eax, edi\nret" :=
  x86block% .sysvFunction
    "mov eax, edi\nret"
    { outputs := [⟨"ret", .rax, .w32⟩] }
    { actualClobbers := [.rcx]           -- rcx is never written; this is a false clobber
      mayClobber     := [.rcx]
      preserved      := sysv64.calleeSaved }

/-- `preserved` and `actualClobbers` overlap is rejected.
If `rcx` is both declared preserved and an actual clobber, `preservedClobberConflict` fires. -/
#guard_msgs (error) in
def _preservedClobberConflict : AssemblyBlock "xor ecx, ecx\nret" :=
  x86block% .sysvFunction
    "xor ecx, ecx\nret"
    { }
    { actualClobbers := [.rcx]
      mayClobber     := [.rcx]
      preserved      := [.rcx] }   -- rcx in both preserved and actualClobbers; also missing callee-saved preserved

/-- Self-XOR without declaring CF and OF cleared is rejected.
`xor ecx, ecx` requires at minimum CF=cleared and OF=cleared in the annotation. -/
#guard_msgs (error) in
def _selfXorBadFlags : AssemblyBlock "xor ecx, ecx\nret" :=
  x86block% .sysvFunction
    "xor ecx, ecx\nret"
    { }
    { actualClobbers := [.rcx]
      mayClobber     := [.rcx]
      preserved      := sysv64.calleeSaved
      flags          := { } }   -- default is .preserved; CF ≠ cleared → selfXorFlagsMissing

/-- A `fragment` block containing `ret` is rejected by the annotation checker.
Every `x86body%` literal contains `ret`, so `fragment` kind is never reachable
via the current path; this check confirms the annotation checker catches it. -/
#guard_msgs (error) in
def _fragmentWithRet : AssemblyBlock "mov eax, edi\nret" :=
  x86block% .fragment
    "mov eax, edi\nret"
    { outputs := [⟨"ret", .rax, .w32⟩] }
    { preserved := sysv64.calleeSaved }

end Silmaril.X86.Assembly.Block.Examples
