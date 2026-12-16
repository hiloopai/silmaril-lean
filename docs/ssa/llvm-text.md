# Quote a nullable LLVM getter

Import [`Silmaril.SSA.LLVMText.Thms`][thms] and put the projected IR
in `llvm% r#"…"#`. The [two Clang clients][examples] contain complete
multiline literals. The [mixed-name client][checks] shows a smaller example
without an attribute group. None requires Clang at library build time.

```lean
module
import Silmaril.SSA.LLVMText.Examples

open Silmaril.SSA.LLVMText Examples

example : lex clangO0.source = clangO0.ir.tokens := clangO0.spelling
example : clangO0.ir.WellFormed := clangO0.wellFormed
example : clangO0.ir.Translates clangO0.ir.translate := clangO0.ir.translate_correct
example : clangO2.ir.run pair readable bytes 32#64 = some (42#32, bytes) := reads_second
```

[Neel Krishnaswami][credit] wrote the typed SSA calculus used by the target.
The reader, quotation and proofs here are original Silmaril developments.
They use the public [scalar LLVM dialect][llvm], [guarded LLVM memory
operations][memory] and [simple SSA profiles][profiles].

## What gets checked

* [`parse s`][parser] returns `Except String (Checked s)`. Use it for
  strings already in a program. The [term elaborator][quote] takes only
  a Lean string literal, reports errors there, and emits constructors plus
  two kernel-reducible proofs. It never interprets IR names as Lean syntax,
  evaluates a supplied Lean term or reads files.
* `spelling` compares the entire token stream to [`Getter.tokens`][syntax].
  This independent grammar constructs uses, branch directions and phi
  predecessors from definitions. Types and dominance are fixed by the two
  paths. `wellFormed` checks names, uniqueness, numbering and bounds.
  Neither proposition depends on the candidate reader. The literal remains
  the index of `Checked`, including its comments and whitespace.
* [`Getter.Translates`][defs] specifies agreement for any proposed SSA body
  on safe inputs. `translate_correct` proves it for `translate`.
  `translate_tree` states the exact external requests before interpretation.
  Prefer `run` to running the unguarded target. `run_eq` proves agreement
  with `eval` even for failed guards. `Examples.clang_agree` compares both
  projected source observations for every pointer, object, grant set and heap.

## Accepted projection

Supply the layout and triple, the pair definition if used, one function and
its complete referenced attribute group if present, in that order. The
reader skips only whitespace and semicolon comments outside strings. It
does not filter unknown instructions, attributes, metadata or other functions.
Use ordinary LLVM spelling, including the colon attached to a block label.

| Component | Accepted form |
| --- | --- |
| Target | Exact `dataLayout` and `x86_64-pc-linux-gnu` in [Syntax][syntax]. Little-endian, address space 0, 64-bit pointers and indices. |
| Signature | `define [dso_local] i32 @name(ptr [noundef] [readonly] [%arg]) [local_unnamed_addr] [#N]`. Square brackets here denote optional fields. |
| Names | Unquoted ASCII letters, `_`, `.`, `$`, then also digits and `-`. No `llvm.` function names. Numeric locals use consecutive canonical decimals from 0. Omitted argument and entry label each take the next slot. Blocks and values share the counter and namespace. |
| Local storage | Optional `alloca ptr`, one store of the argument and two pointer reloads, all aligned to 8. One reload feeds the comparison and one feeds the GEP on the read edge. |
| Control flow | `icmp eq/ne ptr …, null` and `br i1`. Read block first, optional empty zero block, then join. The `phi i32` selects the load or literal zero in either incoming order. Return that phi. |
| Field | Mandatory `getelementptr inbounds` on `i8` with a canonical `i64` index in [0, 2⁶³), or on a named unpacked `{ i32, i32 }` with `i32 0, i32 1` (offset 4). Exactly one ordinary `load i32`, align 4 or 8. |
| Group | Canonical `#N`, N < 2³¹. [`groupTokens`][syntax] fixes every attribute, key, value and order. The spill form has `noinline nounwind optnone uwtable` and a frame-pointer setting. The direct form has `mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: read) uwtable`. Both include the exact Clang 19 target settings shown in the clients. |

The header flags, group number, shape, names, comparison polarity, incoming
order, GEP and load alignment determine the spelling. Fixed tokens such as
`inbounds`, the target layout and the spill alignment have no alternative
interpretation. A missing group definition fails even if the body matches.
No other effects or attributes are admitted, including `nonnull`,
`dereferenceable`, return ranges, other `memory` contracts, extra GEP flags,
`poison`, `undef`, atomics, volatile accesses, calls and instruction metadata
such as `!tbaa`. Do not delete those to make a function pass. The [regressions][checks]
check diagnostics including bad uses, predecessors, types and trailing input.

## Observation and limits

The source model starts with defined pointer bits, initialized bytes and
a caller-supplied live object with correct provenance. Null returns zero
without reading caller memory. The private stack slot is modeled by its
typed contents, assuming successful fresh allocation and no escape.
The code has no concurrent access, exceptions or external calls.
The model observes a returned i32 and the entire unchanged caller heap.
It does not observe local stack traffic or interpret code-generation settings.

On the non-null path, `Safe` requires the public `Ready` predicate for
the computed address. This includes object bounds, no wrap, four readable
bytes **within the object** and the stated alignment. The SSA interpreter
separately checks a read grant. A failed guard or denied access yields
`none`. This is a conservative defined-execution model. It does not
classify poison, UB and permission failure separately.

The proofs concern this positive grammar and its semantics. They do not
certify full LLVM syntax or semantics, a C frontend, an optimizer, stack
allocation success, external linkage, module flags or machine code.
In particular the layout-to-offset rule is specialized to this pair.
An early return lowered through an additional i32 stack slot, other
struct layouts and other Clang versions or target settings can fail admission.

## Reproduce and generate a literal

In a scratch directory compile just this original, valid example with
Debian Clang 19.1.7 (3+b1). Disabling strict aliasing avoids generating
load metadata. The default numbered output is used here.

```sh
cat >getter.c <<'C'
struct Pair { int first, value; };
int getter(const struct Pair *p) { return p ? p->value : 0; }
C
for opt in 0 2; do
  clang-19 -target x86_64-pc-linux-gnu -S -emit-llvm -fno-strict-aliasing \
    -O"$opt" getter.c -o "O$opt.ll"
done
```

For these two exact outputs only, drop the ModuleID comment and
`source_filename` before the target and the unreferenced
`!llvm.module.flags` / `!llvm.ident` footer with its numbered records.
These carry compiler identification, wchar size, PIC/PIE, unwind-table and
frame-pointer settings. Keep the function and attribute group verbatim.
The generator pins the whole input before slicing and chooses a raw string
delimiter that cannot occur in the literal. Review any different module
independently before choosing its projection.

```sh
python3 - <<'PY' > Client.lean
from hashlib import sha256
from pathlib import Path

pins = {
    0: "ba70d0eb088fdb33b2a1838d4349b177769e2de7a3f4d25fb3da67504126a5d5",
    2: "4d1df735a016699e9841d2d8ee15093f1d3fc83ad41145a34eaa2b2a6d97feac",
}
print("module\nimport Silmaril.SSA.LLVMText.Thms")
for opt, pin in pins.items():
    data = Path(f"O{opt}.ll").read_bytes()
    if sha256(data).hexdigest() != pin:
        raise SystemExit(f"review changed O{opt}.ll before projecting")
    text = data.decode("ascii")
    ir = text[text.index("target datalayout"):text.index("\n!llvm.module.flags")]
    fence = "#"
    while '"' + fence in ir:
        fence += "#"
    print(f'def getter{opt} := llvm% r{fence}"{ir}"{fence}')
    print(f"example : getter{opt}.ir.Translates getter{opt}.ir.translate := "
          f"getter{opt}.ir.translate_correct")
PY
```

From the repository root, set `scratch` to that directory and run

```sh
lake build --wfail +Silmaril.SSA.LLVMText.Checks
lake env lean -DautoImplicit=false -DwarningAsError=true "$scratch/Client.lean"
lake env leanchecker --fresh Silmaril.SSA.LLVMText.Checks
make check CHECK_TARGETS=+Silmaril.SSA.LLVMText.Checks
```

The checks audit the certificates and theorems against the three permitted
axioms. The parser rejection tests run during elaboration. No negative input
is sent to a compiler.

## References

LLVM 19.1 Language Reference Manual, especially [identifiers][ids],
[data layout][layout], [attributes][attrs], [GEP][gep], [load][load],
[phi][phi] and [poison][poison]. The [MLIR LLVM dialect][mlir] describes
the related scalar interface.

[thms]: ../../Silmaril/SSA/LLVMText/Thms.lean
[defs]: ../../Silmaril/SSA/LLVMText/Defs.lean
[syntax]: ../../Silmaril/SSA/LLVMText/Syntax.lean
[parser]: ../../Silmaril/SSA/LLVMText/Parser.lean
[quote]: ../../Silmaril/SSA/LLVMText/Quote.lean
[examples]: ../../Silmaril/SSA/LLVMText/Examples.lean
[checks]: ../../Silmaril/SSA/LLVMText/Checks.lean
[credit]: ../../NOTICES/KrishnaswamiSSA/README.md
[llvm]: ../../Silmaril/SSA/MLIR/LLVM/Defs.lean
[memory]: ../../Silmaril/SSA/SQLite/LLVMLifting/Thms.lean
[profiles]: ../../Silmaril/SSA/SimpleProfiles/Thms.lean
[ids]: https://releases.llvm.org/19.1.0/docs/LangRef.html#identifiers
[layout]: https://releases.llvm.org/19.1.0/docs/LangRef.html#data-layout
[attrs]: https://releases.llvm.org/19.1.0/docs/LangRef.html#function-attributes
[gep]: https://releases.llvm.org/19.1.0/docs/LangRef.html#getelementptr-instruction
[load]: https://releases.llvm.org/19.1.0/docs/LangRef.html#load-instruction
[phi]: https://releases.llvm.org/19.1.0/docs/LangRef.html#phi-instruction
[poison]: https://releases.llvm.org/19.1.0/docs/LangRef.html#poison-values
[mlir]: https://mlir.llvm.org/docs/Dialects/LLVM/
