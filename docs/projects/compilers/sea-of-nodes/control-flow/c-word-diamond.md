# An unsigned C word diamond

The fixture defines `unsigned long word_diamond(unsigned long x, unsigned
long y)`. Its equal edge returns `x + y` and its unequal edge returns
`x - y`. The Lean module has empty import, type and state declarations and
one named definition. Every body in this fragment has the same signature.
The module requires unique function symbols. [C source][source] ·
[Lean definitions][definitions] · [Checked fixture][example]

## Compact C and the source boundary

`Compact.Defs` recognizes a single function in typed Ail. Its signed
`int` fragment supports initialized bindings, terminal branches, addition
with checked signed overflow, and greater-than. It retains source
locations and a checked projection to Ail, with evaluator agreement at
the C0 boundary. `Compact.Scalar` has unqualified LP64 integer types
including `unsigned long`, typed slots, literals and casts. Its
arithmetic and comparison operators are outside that expression grammar.
`Compact.Flow` factors out declaration order, branch selection and
early return. This fragment supplies unsigned word expressions to the
same `C.Flow.Stmt.run` interpreter. [Compact C][compact] ·
[Compact scalar][scalar] · [Flow][flow]

The Compact C codecs serialize admitted trees. The template dialect adds
scoped, checked holes for signed-`int` expressions and statements. The
layout dialect models read-only, live struct and array layouts. The
layout-scalar adapter links an initialized signed-`int` member read to a
private scalar slot. [Codec][codec] · [Templates][template] ·
[Layout][layout] · [Layout-scalar adapter][layout-scalar]

The C-facing profile is C17 for the x86-64 SysV LP64 target. It uses
8-bit bytes, 32-bit `int` and 64-bit `unsigned long`. Each initialized
parameter and the return are unqualified `unsigned long`. Parameter
references undergo lvalue-to-rvalue conversion. `unsigned long` is
above the rank of `int`, so integer promotion leaves both operands
unchanged. The usual arithmetic conversions leave them in the same
type. Addition and subtraction return `unsigned long` modulo 2⁶⁴.
Equality and inequality return an `int` with value 0 or 1. The Flow
interpreter encodes those two values as words solely for the nonzero
branch test. The ABI boundary in Lean is two typed argument values and
one return value. Register placement, stack layout and native calls are
outside this model. [C17 draft, §§6.2.5, 6.3, 6.5.6, 6.5.9][c17] ·
[SysV AMD64 ABI][sysv]

C evaluates the condition and then only the selected return statement.
Its binary operand evaluation order is unspecified. The Lean evaluator
reads the left parameter and then the right, which gives the same result
in either order because they are initialized, immutable, pure reads.
Every admitted operation is defined for every input word. No arithmetic
overflow or underflow is UB in this profile. The AST has no way to express
globals, memory access, pointers, volatile reads, calls, assignment,
fallthrough, casts, shifts, division or signed arithmetic.
[C17 draft, §§6.5, 6.8.4.1, 6.8.6.4][c17]

## Source and extraction

The fixture is a header-free C17 translation unit. The original source
and its preprocessed TU both have SHA-256
`26852e25212bc1e4ebd6b1da40b660e270bbf2d90cf8119e94288df55b161118`.
The host check uses Debian amd64 Clang 19.1.7 (`clang-19` package
`1:19.1.7-3+b1`, executable SHA-256
`0a3c55936ac43954fbe4914e6e73b577ca9e35e75d89ef13d3e28c187f41ca1a`).
It checks the target width macros and sends the preprocessed TU to Clang
with `--target=x86_64-unknown-linux-gnu -std=c17 -pedantic-errors`.
The extracted declaration has Clang type
`unsigned long (unsigned long, unsigned long)`, parameters `x`, `y`,
and half-open byte span `[0, 121)` in the TU, from the first token at
line 1 column 1 through the brace at line 6 column 1. [Clang package][clang] ·
[Host check][host]

The adapter uses the existing cfront JSON decoder. It projects one
external definition, two named unqualified formals, one explicit
`if/else`, and one unbraced return per arm. It checks comparison and
arithmetic types and operators, and resolves each converted parameter
reference by Clang declaration identity. It ignores Clang's implicit
typedef declarations and documentation comments. Other explicit
declarations, attributes, alternative statement shapes, additional
conversions, and other expression nodes or operators are rejected.
The replay checks rejections for a volatile formal, a global, and
multiplication. It compares the extracted name and AST against the
symbol lookup in the checked Lean module. [cfront decoder][decoder] ·
[Adapter][adapter]

Clang parsing, source hashes, spans and target metadata are host
evidence. The Lean theorems take the AST and the checked syntactic
relation as input. C preprocessing, Clang's parse and type judgments,
and any compiler's code generation are outside the theorem.

## Checked IR bodies

`Body.LowersTo` relates the AST to its emitted typed diamond, fixing
the condition, ordered producer wires and Phi inputs. It uses the
`WordOp` and lowerings from #5685. The false predecessor is stored
first. The total, effect-free arm expressions can be computed at
entry before the target selects the result. `run_eq_mlir` gives the
same C return as the scoped MLIR body and preserves arbitrary caller
state. `rtl_returns_iff` characterizes the machine RTL.SSA oracle
return, including unchanged memory. `lambdaSSA_eval_iff` characterizes
λSSA exit at label zero with the encoded result and unchanged ambient
state. The proofs quantify over both inputs and cover both edges.
The fixture checks the two emitted edge operands, RTL well-formedness,
λSSA typing, and wrapping return cases on both edges. [Theorems][thms] ·
[Fixture][example] · [#5685][pr5685]

The named projection into #5688 uses the sole `Signature.ulongBinary`
row and fixes the ABI and contract indices to the singleton SysV LP64
and pure total profiles. The interface maps the C symbol to that row
with empty type, state and import tables. Checked `findBody?` calls
select the source AST and its diamond in the same row.
`module_lowers` applies the syntactic graph pointwise at that interface.
[Typed module lookup][example] · [#5688][pr5688]

## Replay

```sh
lake build --wfail +Silmaril.Compiler.C.WordDiamond.Example +Silmaril.Compiler.Clang.Json.Defs
tests/cfront/word-diamond/check.sh
make check CHECK_TARGETS='+Silmaril.Compiler.C.WordDiamond.Example +Silmaril.Compiler.Clang.Json.Defs'
lake env leanchecker Silmaril.Compiler.C.WordDiamond.Defs
lake env leanchecker Silmaril.Proofs.Compiler.C.WordDiamond.Correctness
lake env leanchecker Silmaril.Compiler.C.WordDiamond.Thms
lake env leanchecker Silmaril.Compiler.C.WordDiamond.Example
```

[source]: ../../../../../tests/cfront/word-diamond/word_diamond.c
[definitions]: ../../../../../Silmaril/Compiler/C/WordDiamond/Defs.lean
[example]: ../../../../../Silmaril/Compiler/C/WordDiamond/Example.lean
[thms]: ../../../../../Silmaril/Compiler/C/WordDiamond/Thms.lean
[compact]: ../../../../../Silmaril/Compiler/C/Compact/Thms.lean
[scalar]: ../../../../../Silmaril/Compiler/C/Compact/Scalar/Defs.lean
[flow]: ../../../../../Silmaril/Compiler/C/Compact/Flow/Defs.lean
[codec]: ../../../../../Silmaril/Compiler/C/Compact/Codec.lean
[template]: ../../../../../Silmaril/Compiler/C/Compact/Template/Thms.lean
[layout]: ../../../../../Silmaril/Compiler/C/Compact/Layout/Thms.lean
[layout-scalar]: ../../../../../Silmaril/Compiler/C/Compact/LayoutScalar/Thms.lean
[decoder]: ../../../../../Silmaril/Compiler/Clang/Json/Defs.lean
[adapter]: ../../../../../tests/cfront/word-diamond/Extract.lean
[host]: ../../../../../tests/cfront/word-diamond/check.sh
[c17]: https://www.open-std.org/jtc1/sc22/wg14/www/docs/n2176.pdf
[sysv]: https://gitlab.com/x86-psABIs/x86-64-ABI
[clang]: https://snapshot.debian.org/package/llvm-toolchain-19/1%3A19.1.7-3%2Bb1/
[pr5685]: https://github.com/hiloopai/silmaril-lean/pull/5685
[pr5688]: https://github.com/hiloopai/silmaril-lean/pull/5688
