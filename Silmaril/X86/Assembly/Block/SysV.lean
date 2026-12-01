module

public import Silmaril.X86.Assembly.Block.Defs

/-!
# System V AMD64 register maps and function-block builder

This module provides ergonomic helpers for whole System V AMD64 functions
declared as `AssemblyBlock`s with `kind = .sysvFunction`.

## ABI-defined vs independently proved

The helpers here map **argument and return registers** as defined by the
System V AMD64 psABI (`sysv64`): integer arguments in `rdi, rsi, rdx, rcx, r8, r9`;
integer return in `rax`.  The callee-saved registers `rbx, rbp, r12–r15` are
declared as `preserved` in the standard callee map.

`SysV.FunctionBlock.build` validates that:

* The callee-saved registers are not in `actualClobbers`.
* The block ends with `ret`.
* All annotation consistency conditions from `checkAnnotations` hold.

It does **not** prove System V ABI conformance in the semantic sense (the
`AbiFunction.SysV` or `AbiFunction.SysVRealizes` judgements from
`AbiFunction/Defs.lean`), which requires machine execution and frame reasoning.
The `FunctionBlock.toFunctionObject` projection provides the
`PureLeaf.FunctionObject` for downstream semantic validation.

## Limitations

Only the `Body.checkProfile` instruction subset is admitted.  Stack frames,
memory accesses, callee-saved spill/restore, SSE, and floating point require
the full `AbiFunction` assembler.
-/

@[expose] public section

namespace Silmaril.X86.Assembly.Block.SysV

open Silmaril.X86 (Reg sysv64)
open Silmaril.X86.Assembly.Block

/-! ### Standard SysV register maps -/

/-- The *n*-th integer argument register (0-indexed) for System V AMD64:
`rdi, rsi, rdx, rcx, r8, r9`.  Returns `none` for `n ≥ 6`. -/
def argReg? (n : Nat) : Option Reg :=
  sysv64.intArgRegs.getElem? n

/-- `VarBinding` for the *n*-th SysV integer argument register (64-bit).
Returns `none` if `n ≥ 6`. -/
def argVarBinding? (n : Nat) (name : String) : Option VarBinding :=
  (argReg? n).map fun r => { name, reg := r, width := .w64 }

/-- `VarBinding` for the first SysV integer return register (`rax`, 64-bit). -/
def retVarBinding (name : String) : VarBinding :=
  { name, reg := .rax, width := .w64 }

/-- `VarBinding` for the first SysV integer return register (`rax`, **32-bit** view).
Use this when the function returns a 32-bit value via EAX. -/
def retVarBinding32 (name : String) : VarBinding :=
  { name, reg := .rax, width := .w32 }

/-- The six SysV callee-saved registers, declared as `preserved`. -/
def defaultCalleeSaved : List Reg :=
  sysv64.calleeSaved   -- [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- Input variable bindings for the first `n` SysV argument registers.
`names` has length `n`; names beyond `n` and beyond 6 are dropped. -/
def argInputBindings (names : List String) : List VarBinding :=
  ((List.range names.length).zip names |>.take 6).filterMap fun (n, name) => argVarBinding? n name

/-! ### Annotated function-block data -/

/-- Data computed by `FunctionBlock.annot`: the `VarMap` and `ClobberDecl`
for a standard SysV function with `argNames`, `retName`, and `extraClobbers`. -/
structure FunctionAnnot where
  vars     : VarMap
  clobbers : ClobberDecl

/-- Compute the standard SysV `VarMap` and `ClobberDecl` for a function with
the given argument/return names and extra scratch clobbers.

`retWidth` is the declared return width: use `.w32` for 32-bit returns (EAX,
the common case for int-returning functions) and `.w64` for 64-bit returns. -/
def FunctionAnnot.build
    (argNames    : List String)
    (retName     : String)
    (retWidth    : RegWidth := .w32)
    (extraClobbers : List Reg := [])
    (flagEffects : FlagEffects := {}) : FunctionAnnot :=
  let inputs  := argInputBindings argNames
  let outputs := [{ name := retName, reg := .rax, width := retWidth }]
  let vars    : VarMap := { inputs, outputs }
  let cl      : ClobberDecl := {
    actualClobbers := extraClobbers
    mayClobber     := extraClobbers
    preserved      := defaultCalleeSaved
    flags          := flagEffects
  }
  { vars, clobbers := cl }

/-! ### Ergonomic end-to-end example helpers -/

/-- Check whether the standard SysV annotations are valid for a given literal.
Used in the examples; not an `AssemblyBlock`. -/
def checkSysVAnnot (instrs : List Silmaril.X86.Ext.Instr)
    (annot : FunctionAnnot) : Bool :=
  checkAnnotations instrs .sysvFunction annot.vars annot.clobbers = []

end Silmaril.X86.Assembly.Block.SysV
