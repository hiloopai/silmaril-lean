module

public import Silmaril.X86.Assembly.Block.Notation
public import Silmaril.X86.Assembly.Block.SysV
public import Silmaril.X86.Assembly.Block.Thms
import Silmaril.X86.PureLeaf.Thms
public import Silmaril.X86.PureLeaf.Contract.Defs

/-!
# End-to-end examples and negative checks for `AssemblyBlock`

## Block kinds and `x86body%`

`Body.checkProfile` (gating `x86body%`) requires a terminal `ret`.  Every
`AssemblyBlock` built on top of an `x86body%` literal contains `ret`.  Therefore:

* Only `BlockKind.sysvFunction` is reachable via the current `x86body%` path.
* `BlockKind.fragment` is included in the design for a future "body-without-ret"
  literal; the `_fragmentWithRet` negative check confirms the annotation checker
  rejects the combination.

## Annotation scope

`AssemblyBlock.valid` is a **structural** claim: the annotation declarations are
internally consistent.  It is NOT a semantic claim.  For semantics, see the
`PureLeaf` theorems below (`returnOneBlock_correct`, `copyAndClearBlock_registerCorrect`).

## Semantic proofs

`PureLeaf.check` validates that a `FunctionObject`'s decoded instructions match
a `PureLeaf.Program` (or `List PureLeaf.RegisterOp`), and `PureLeaf.check_sound` /
`PureLeaf.check_registers_sound` promote a decidable `= true` check to a
`Correct` / `RegisterCorrect` proof that covers:

- **Register writes**: the final ABI state has the precise register values.
- **Flag effects**: exact flag values via `evalRegisterOps` and `logicFlagsN`.
- **RSP/RIP** after `ret`: RSP advances by 8 (pops return address), RIP = exit.
- **Return-slot read**: `CallReady.returnSlot` ensures the slot is backed memory.

**EAX zero-extension**: `movI32 rax` / `mov .d (.reg rax) src` write 32 bits
zero-extended: `(1 : BitVec 32).setWidth 64 = 1 : BitVec 64`.  `Correct` captures
this via `Init.constant 1 → Accumulator.rax = 1#64`.  Incoming high bits of RAX
are overwritten; callers must not assume they are preserved.

**Input/output liveness**: the `VarBinding`s in `copyAndClearBlock` and
`returnOneBlock` name the conventional registers for SysV.  They are **declarations**:
`checkAnnotations` does not verify that RDI is read or that RAX is live.
Liveness / definite-assignment proofs require a data-flow analysis beyond the
current scope.
-/

@[expose] public section

namespace Silmaril.X86.Assembly.Block.Examples

open Silmaril.X86 (Reg sysv64)
open Silmaril.X86.PureLeaf (Program FunctionObject check)
open Silmaril.X86.Assembly.Block
open Silmaril.X86.Assembly.Block.SysV

/-! ## Positive annotation examples -/

/-- `copyAndClear`: copies EDI → EAX (zero-extends to 64 bits) and zeroes ECX,
then returns.  ECX is an extra scratch clobber; flags are set by the self-XOR. -/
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

example : copyAndClearBlock.bytes = [0x89, 0xf8, 0x31, 0xc9, 0xc3] := by decide +kernel

/-- `returnOne`: returns the constant 1 as a 32-bit value in EAX.
No scratch clobbers; flags are unchanged (`.preserved` for all). -/
def returnOneBlock : AssemblyBlock "mov eax, imm32 1\nret" :=
  x86block% .sysvFunction
    "mov eax, imm32 1\nret"
    { outputs := [⟨"ret", .rax, .w32⟩] }
    { preserved := sysv64.calleeSaved }

example : returnOneBlock.bytes = [0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3] := by decide +kernel

/-- Transparent composition: lift an existing `Body.Literal` to an annotated block. -/
def composedExample : AssemblyBlock "mov eax, edi\nret" :=
  AssemblyBlock.ofLiteral
    (x86body% "mov eax, edi\nret")
    .sysvFunction
    { inputs  := [⟨"arg0", .rdi, .w64⟩]
      outputs := [⟨"ret",  .rax, .w32⟩] }
    { preserved := sysv64.calleeSaved }
    (by decide +kernel)

example : composedExample.bytes = (x86body% "mov eax, edi\nret").bytes := rfl

/-! ## End-to-end semantic proofs -/

/-- `returnOneProg`: the `PureLeaf.Program` model for "return 1 in EAX".
`eval` computes: EAX = `(1 : BitVec 32).setWidth 64 = 1#64` (zero-extended).
Flags are unchanged (no flag-setting instruction precedes RET in this program). -/
private def returnOneProg : Program :=
  { first := .constant (1 : BitVec 32), rest := [] }

/-- `PureLeaf.check` accepts `returnOneProg` for `returnOneBlock`.
Verified at elaboration time by kernel reduction. -/
example : check returnOneBlock.literal.functionObject returnOneProg = true := by
  decide +kernel

/-- **Semantic soundness**: for every SysV entry scenario, `returnOneBlock` executes
to its first `ret` with:
- RAX = `1#64` (EAX = 1, upper 32 bits zero)
- RSP advanced by 8 (return address popped by RET)
- RIP = exit address
- Memory unchanged

`PureLeaf.Correct` is the full coupling: it tracks the exact instruction trace,
the return-slot read, and the complete ABI state. -/
theorem returnOneBlock_correct :
    Silmaril.X86.PureLeaf.Correct
      returnOneBlock.literal.functionObject returnOneProg :=
  Silmaril.X86.PureLeaf.check_sound (by decide +kernel)

/-- Weaker observational corollary: the 32-bit return value is 1, memory unchanged. -/
theorem returnOneBlock_observational :
    Silmaril.X86.PureLeaf.Observational
      returnOneBlock.literal.functionObject returnOneProg :=
  returnOneBlock_correct.observational

/-- `copyAndClearOps`: the `RegisterOp` model for `copyAndClearBlock`.
`evalRegisterOps` computes:
1. `.copy32 .eax .rdi`: RAX ← `(RDI & 0xFFFFFFFF)#64` (EAX = low 32 of RDI)
2. `.zero32 .ecx`: RCX ← 0; flags ← `logicFlagsN 0#32`
   = {CF=0, PF=1, ZF=1, SF=0, OF=0, AF=undefined}

The flag annotation in `copyAndClearBlock` matches: CF=cleared, OF=cleared,
ZF=defined (it is 1), SF=cleared.  AF=undefined is explicitly declared. -/
private def copyAndClearOps : List Silmaril.X86.PureLeaf.RegisterOp :=
  [.copy32 .eax .rdi, .zero32 .ecx]

/-- `PureLeaf.checkRegisters` accepts `copyAndClearOps` for `copyAndClearBlock`. -/
example : Silmaril.X86.PureLeaf.checkRegisters
    copyAndClearBlock.literal.functionObject copyAndClearOps = true := by
  decide +kernel

/-- **Semantic soundness** for `copyAndClearBlock`: for every SysV entry scenario,
the body executes to its first `ret` with the precise register and flag effects
described by `evalRegisterOps copyAndClearOps`. -/
theorem copyAndClearBlock_registerCorrect :
    Silmaril.X86.PureLeaf.RegisterCorrect
      copyAndClearBlock.literal.functionObject copyAndClearOps :=
  Silmaril.X86.PureLeaf.check_registers_sound (by decide +kernel)

/-! ## SysV builder helper example -/

/-- `SysV.FunctionAnnot.build` computes standard SysV annotations;
`checkSysVAnnot` verifies them at elaboration time. -/
example :
    let annot := FunctionAnnot.build ["arg0"] "result" .w32 [.rcx]
      { carry := .cleared, overflow := .cleared, zero := .defined,
        sign := .cleared, parity := .defined, adjust := .undefined }
    checkSysVAnnot
      (x86body% "mov eax, edi\nxor ecx, ecx\nret").instructions annot = true :=
  by decide +kernel

/-! ## Structural property proofs on concrete blocks -/

example : returnOneBlock.clobbers.preserved = sysv64.calleeSaved := rfl

/-- RBX is callee-saved and is not in `actualClobbers`. -/
example : returnOneBlock.clobbers.actualClobbers.contains .rbx = false :=
  sysv_calleeSaved_not_clobbered returnOneBlock rfl .rbx (by decide +kernel)

/-- RCX is not in `preserved` for `copyAndClearBlock` (it is a scratch clobber). -/
example : copyAndClearBlock.clobbers.preserved.contains .rcx = false := by decide +kernel

/-! ## Negative checks (direct `checkAnnotations` assertions)

Each test proves that `checkAnnotations` returns the specific expected error,
using `decide +kernel` for kernel-verified evaluation.  Direct tests are
preferred over `#guard_msgs` because the `decide +kernel` failure message
format varies across nightlies and may include internal elaboration details.
-/

-- `w64` for a 32-bit-write (EAX via `mov .d`) output is rejected.
-- `instrIs32BitWrite (.mov .d (.reg .rax) .rdi) = true`, so declaring the
-- output at `w64` triggers `outputWidthMismatch`.
example : checkAnnotations
    (x86body% "mov eax, edi\nret").instructions
    .sysvFunction
    { outputs := [⟨"ret", .rax, .w64⟩] }
    { preserved := sysv64.calleeSaved }
    = [.outputWidthMismatch "ret"] := by decide +kernel

-- A false clobber (register not written) is rejected.
-- `rcx` is not written by `mov eax, edi; ret`, so declaring it as
-- `actualClobbers` triggers `falseClobber`.
example : checkAnnotations
    (x86body% "mov eax, edi\nret").instructions
    .sysvFunction
    { outputs := [⟨"ret", .rax, .w32⟩] }
    { actualClobbers := [.rcx], mayClobber := [.rcx],
      preserved := sysv64.calleeSaved }
    = [.falseClobber .rcx] := by decide +kernel

-- `preserved` and `actualClobbers` overlap is rejected.
-- `rcx` in both triggers `preservedClobberConflict`.  The self-XOR with
-- default `flags = {}` also triggers `selfXorFlagsMissing` (check C8).
example : checkAnnotations
    (x86body% "xor ecx, ecx\nret").instructions
    .sysvFunction
    { }
    { actualClobbers := [.rcx], mayClobber := [.rcx], preserved := [.rcx] }
    = [.preservedClobberConflict .rcx, .selfXorFlagsMissing] := by decide +kernel

-- Self-XOR without declaring CF and OF cleared is rejected.
-- Default `FlagEffects {}` has `.preserved` for all flags; `selfXorFlagsOk`
-- requires CF = cleared and OF = cleared, so `selfXorFlagsMissing` is emitted.
example : checkAnnotations
    (x86body% "xor ecx, ecx\nret").instructions
    .sysvFunction
    { }
    { actualClobbers := [.rcx], mayClobber := [.rcx],
      preserved := sysv64.calleeSaved, flags := { } }
    = [.selfXorFlagsMissing] := by decide +kernel

-- A `fragment` block containing `ret` is rejected.
-- Every `x86body%` literal ends with `ret`, so this combination is
-- unreachable; `fragmentContainsRet` confirms the boundary is enforced.
example : checkAnnotations
    (x86body% "mov eax, edi\nret").instructions
    .fragment
    { outputs := [⟨"ret", .rax, .w32⟩] }
    { preserved := sysv64.calleeSaved }
    = [.fragmentContainsRet] := by decide +kernel

end Silmaril.X86.Assembly.Block.Examples
