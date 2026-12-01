# x86 Assembly Block Annotations

`AssemblyBlock` adds an annotation layer to the existing `Assembly.Body.Literal`
(the checked literal from `x86body%`, PR #6661).

## Scope: syntactic annotation, not semantic model

`AssemblyBlock.valid` is a **structural** claim.  `checkAnnotations` analyses the
*instruction list* syntactically and validates the declared clobbers/preserves
against the syntactic write set.

What `checkAnnotations` does **not** check:

- **Liveness**: whether a declared input register is actually read, or whether a
  declared output register is actually written before exit.  Input/output
  `VarBinding`s are **declarations** that name register roles.
- **RET semantics**: `ret` writes RSP (pops the return address) and reads an
  8-byte slot from the stack.  This is modelled by `PureLeaf.CallReady` and
  `PureLeaf.Correct` (see the end-to-end examples), not by `checkAnnotations`.
- **Full SysV ABI conformance**: frame layout, red zone, alignment.  Proved by
  `AbiFunction.SysV`.

## Actual vs may clobbers — precise definitions

| Field | Meaning |
|---|---|
| `actualClobbers` | Registers the annotation declares as **syntactically written** by the instructions (write-destination set).  Not the same as "necessarily changes value": writing the same value is still a write. |
| `mayClobber` | Conservative upper bound.  Overdeclaring is permitted.  Underdeclaring is not checked. |
| `preserved` | Registers the annotation claims are unchanged.  Mechanically enforced: `preserved ∩ actualClobbers = ∅`. |

## 32-bit write / EAX zero-extension

`movI32 rax` / `mov .d (.reg rax) src` write only 32 bits into EAX, with the
upper 32 bits of RAX **zero-extended** (cleared to 0).  This is captured by
`PureLeaf.Init.constant v → Accumulator.rax = (v : BitVec 32).setWidth 64`.
Callers expecting a full 64-bit quantity from a 32-bit write receive the
zero-extended value.

Declaring such an output at `w64` is **rejected** by `checkAnnotations`
(check 3: `outputWidthMismatch`).  Callers consuming the EAX view must declare
`w32`.  A self-XOR (`xor r, r`) zeroes all 64 bits; its output is correctly
declared at `w64`.

## Mechanical checks (10 total, all enforced at elaboration time)

`checkAnnotations` runs at elaboration time (via `decide +kernel`).

| # | Error | Condition |
|---|---|---|
| 1 | `duplicateVarName` | Two variables with the same name |
| 2 | `duplicateVarReg` | Two variables mapping to the same register |
| 3 | `outputWidthMismatch` | Declaring `w64` for a 32-bit-write output (EAX zero-extension) |
| 4 | `actualNotSubsetOfMay` | `actualClobbers ⊄ mayClobber` |
| 5 | `preservedClobberConflict` | `preserved ∩ actualClobbers ≠ ∅` |
| 6 | `undeclaredClobber` | Body writes a register not in `actualClobbers` or output vars |
| 7 | `falseClobber` | `actualClobbers` claims a register not written by any instruction |
| 8 | `selfXorFlagsMissing` | `xor r,r` without CF=cleared, OF=cleared, ZF=defined, SF=cleared |
| 9 | `fragmentContainsRet` / `sysvFunctionMissingRet` | Kind/`ret` mismatch |
| 10 | `sysvCalleeSavedClobbered` | SysV callee-saved register in `actualClobbers` |

**Permitted**: overdeclaring `mayClobber`.
**Rejected**: overdeclaring `actualClobbers` (false write claim).

The 10 checks are factored into private helper functions; `checkAnnotations` is
their `++` concatenation.  `Thms.lean` exploits this structure to prove the
soundness claims.

## Block kinds and `x86body%`

| Kind | Has `ret` | Callee-saved obligation | Status |
|---|---|---|---|
| `sysvFunction` | Yes | Must mark as `preserved` | ✅ Reachable via `x86body%` |
| `fragment` | No | None | ⬜ Future: needs "body-without-ret" literal |

`Body.checkProfile` (gating `x86body%`) requires a terminal `ret`.  Every
`AssemblyBlock` from `x86body%` contains `ret`, so only `sysvFunction` is
currently reachable.  Using `fragment` with an `x86body%` literal is rejected
by check 9 (`fragmentContainsRet`).

## Structural soundness (proved, no sorry)

The five structural theorems in `Thms.lean` are proved unconditionally using
the factored `checkXxx_subset` lemmas:

1. `preserved_disjoint_clobbers`: `r ∈ preserved → r ∉ actualClobbers`
2. `actual_subset_may`: `r ∈ actualClobbers → r ∈ mayClobber`
3. `sysvFunction_has_ret`: the instruction list contains `ret`
4. `fragment_no_ret`: the instruction list does not contain `ret`
5. `sysv_calleeSaved_not_clobbered`: no SysV callee-saved in `actualClobbers`

## End-to-end semantic proof

`Examples.lean` proves `PureLeaf.Correct` and `PureLeaf.RegisterCorrect` for
two concrete blocks using `PureLeaf.check_sound` / `PureLeaf.check_registers_sound`
(both are `decide +kernel` proofs at elaboration time).

`PureLeaf.Correct` covers the full execution:
- Exact register writes (including EAX zero-extension for `mov eax, imm32 1`)
- Exact flag effects (via `evalRegisterOps` / `logicFlagsN`)
- RSP advanced by 8 (RET pops the return address)
- RIP = exit address
- Memory unchanged

## Composing with `x86body%`

```lean
-- Using the macro (sugar over x86body% + ofLiteral)
def myBlock : AssemblyBlock "mov eax, edi\nret" :=
  x86block% .sysvFunction
    "mov eax, edi\nret"
    { outputs := [⟨"ret", .rax, .w32⟩] }
    { preserved := sysv64.calleeSaved }

-- Transparent composition with an existing literal
def myBlock2 : AssemblyBlock "mov eax, edi\nret" :=
  AssemblyBlock.ofLiteral
    (x86body% "mov eax, edi\nret") .sysvFunction
    { outputs := [⟨"ret", .rax, .w32⟩] }
    { preserved := sysv64.calleeSaved }
    (by decide +kernel)

-- Semantic proof (elaboration-time decide +kernel)
theorem myBlock2_correct :
    PureLeaf.Correct myBlock2.literal.functionObject
      { first := .constant 1, rest := [] } :=
  PureLeaf.check_sound (by decide +kernel)
```

## SysV argument/return register map

`SysV.FunctionAnnot.build` computes the standard SysV annotations:

```lean
let annot := SysV.FunctionAnnot.build
  ["arg0", "arg1"]   -- names for rdi, rsi
  "result"            -- name for rax
  .w32                -- 32-bit return (EAX); note: EAX = RAX & 0xFFFFFFFF
  [.rcx]              -- extra scratch clobbers
  { carry := .cleared, overflow := .cleared, ... }
```

This does **not** prove SysV ABI conformance (frame, alignment, red zone).
That is `AbiFunction.SysVRealizes`, which requires machine execution.

## Roadmap

| Task | Status |
|---|---|
| Body profile subset (movI32, mov.d, xor r,r, ret) | ✅ Done |
| Width mismatch check (EAX vs RAX zero-extension) | ✅ Done |
| Self-XOR flag consistency | ✅ Done |
| SysV callee-saved annotation check | ✅ Done |
| All 5 structural soundness theorems proved (no sorry) | ✅ Done |
| End-to-end semantic proofs via PureLeaf.check_sound | ✅ Done |
| `fragment` kind with "body-without-ret" literal | ⬜ Future |
| Extend to memory-write blocks (SideEffect enforcement) | ⬜ Future |
| Stack-frame functions | ⬜ Full `AbiFunction` path |
