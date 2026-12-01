# x86 Assembly Block Annotations

`AssemblyBlock` adds an annotation layer to the existing `Assembly.Body.Literal`
(the checked literal from `x86body%`, PR #6661).

## What it adds

| Feature | Where |
|---|---|
| Named variable-to-register bindings with declared width | `VarBinding`, `VarMap` |
| Actual/may-clobber classification | `ClobberDecl.actualClobbers`, `.mayClobber` |
| Preserved register declarations | `ClobberDecl.preserved` |
| Per-flag outcome annotations (CF/PF/AF/ZF/SF/OF) | `FlagEffects`, `FlagOutcome` |
| Fragment vs whole SysV function distinction | `BlockKind` |
| Mechanical annotation checker | `checkAnnotations` |
| `x86block%` macro | `Block/Notation.lean` |
| SysV argument/return register helper | `Block/SysV.lean` |

## Mechanical checks (not trusted facts)

`checkAnnotations` runs at elaboration time (via `decide +kernel`).  Errors:

1. **Duplicate variable names** – two vars with the same name.
2. **Duplicate register bindings** – two vars mapping to the same register.
3. **Output width mismatch** – declaring a 32-bit-write output at `w64`
   (`movI32`/`mov .d` write 32 bits zero-extended; `EAX ≠ RAX` for annotation purposes).
4. **`actualClobbers ⊄ mayClobber`** – actual not a subset of may.
5. **Preserved/clobber conflict** – a register in both `preserved` and `actualClobbers`.
6. **Undeclared clobber** – body writes a register not in `actualClobbers` or output vars.
7. **False clobber** – `actualClobbers` claims a register not written by any instruction.
8. **Self-XOR flag mismatch** – `xor r,r` requires CF=cleared, OF=cleared, ZF=defined, SF=cleared.
9. **Fragment with `ret`** – a `fragment` block must not contain `ret`.
10. **SysV function without `ret`** – a `sysvFunction` block must end with `ret`.
11. **SysV callee-saved clobber** – `sysvFunction` must not declare `rbx/rbp/r12-r15` as actual clobbers.

**Permitted**: overdeclaring `mayClobber` (conservative upper bound).
**Rejected**: overdeclaring `actualClobbers` (false write claim).

## Block kinds

| Kind | Has `ret` | Callee-saved obligation | Typical use |
|---|---|---|---|
| `fragment` | No | None | Inline fragment, falls through |
| `sysvFunction` | Yes | Must mark as `preserved` | Complete ABI function |

A `fragment` is data from Lean's perspective—it is never called; the body is an
opaque byte sequence attached to a proof object.

## Composing with `x86body%`

`AssemblyBlock.ofLiteral` lifts any `Body.Literal` to an annotated block.
The `x86block%` macro is sugar over `x86body%` + `ofLiteral`:

```lean
-- Using the macro
def myBlock : AssemblyBlock "mov eax, edi\nret" :=
  x86block% .sysvFunction
    "mov eax, edi\nret"
    { outputs := [⟨"ret", .rax, .w32⟩] }
    { preserved := sysv64.calleeSaved }

-- Equivalent: lifting an existing literal
def myBlock2 : AssemblyBlock "mov eax, edi\nret" :=
  AssemblyBlock.ofLiteral
    (x86body% "mov eax, edi\nret")
    .sysvFunction
    { outputs := [⟨"ret", .rax, .w32⟩] }
    { preserved := sysv64.calleeSaved }
    (by decide +kernel)
```

## SysV argument/return register map

`SysV.FunctionAnnot.build` computes the standard SysV annotations:

```lean
let annot := SysV.FunctionAnnot.build
  ["arg0", "arg1"]   -- names for rdi, rsi
  "result"            -- name for rax
  .w32                -- 32-bit return (EAX)
  [.rcx]              -- extra scratch clobbers
  { carry := .cleared, overflow := .cleared, ... }
```

This does **not** prove SysV ABI conformance (frame, alignment, red zone).
That is `AbiFunction.SysV` / `AbiFunction.SysVRealizes`, which requires
machine execution.  `AssemblyBlock` is a syntactic annotation layer;
`AbiFunction.SysVRealizes` is the semantic claim.

## Roadmap

| Task | Status |
|---|---|
| Restrict to `Body.checkProfile` subset (movI32, mov.d, xor r,r, ret) | ✅ Done |
| Width mismatch check (EAX vs RAX) | ✅ Done |
| Self-XOR flag consistency | ✅ Done |
| SysV callee-saved annotation check | ✅ Done |
| Conditional soundness theorems | ✅ Done (pending Task.* proofs) |
| Close 5 Task.* proofs by `decide` | ⬜ Follow-up PR |
| Extend to memory-write blocks | ⬜ Future work |
| Extend to stack-frame functions | ⬜ Full `AbiFunction` path |
| Mixed/memory blocks | ⬜ Requires semantic model extension |
