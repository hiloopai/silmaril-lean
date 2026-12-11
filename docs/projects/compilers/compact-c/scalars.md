# Compact C scalar expressions

The scalar dialect lives in `Silmaril.Compiler.C.Compact.Scalar`. Import
`Silmaril.Compiler.C.Compact.Scalar.Defs` for execution or
`Silmaril.Compiler.C.Compact.Scalar.Thms` for the proofs. It supports decimal
integer constants, typed reads from initialized slots, and nested explicit
integer casts using the C0 integer layout and conversion functions. The ABI
has 8-bit bytes and the following type set.

| Wire type | C type | Value range |
| --- | --- | --- |
| `i8`, `u8` | `signed char`, `unsigned char` | −128 through 127, 0 through 255 |
| `i32`, `u32` | `int`, `unsigned int` | −2³¹ through 2³¹−1, 0 through 2³²−1 |
| `i64`, `u64` | `long`, `unsigned long` | −2⁶³ through 2⁶³−1, 0 through 2⁶⁴−1 |

Constants are nonnegative and must fit `i32`, `u32`, `i64` or `u64`. The
canonical Ail constants use decimal spelling and the corresponding absent,
`U`, `L` or `UL` suffix. Narrow values enter through casts or slots. Negative
values enter through signed slots. The fragment excludes plain `char`, short
and long long, `_Bool`, enums, pointer conversions, other literal spellings,
unary operators, and implicit promotions.

A cast preserves an in-range value. An unsigned destination takes the
nonnegative residue modulo 2 to the destination bit width. A signed destination
outside its range produces `C0.Stop.unsupported`. C permits an
implementation-defined result or an implementation-defined signal for such a
conversion. C0 takes the wrapping result. The Core witness below observes
that result with the captured runtime.
A missing slot or a value outside the slot's annotated range also produces
`unsupported`. These stops report fragment refusals. They make no C undefined
behavior judgment.

## Wire fixtures and execution

The [wire codec](../../../../Silmaril/Compiler/C/Compact/Scalar/Codec.lean) reads
one `compact-c-scalars-v1` S-expression. Its first child is the list of slot
types and its second child is the expression. Indices are zero-based and each
slot occurrence must match its declared type. The reader caps input at 16 KiB,
256 slots, and 256 expression nodes. The renderer emits canonical wire text.

```sexp
(compact-c-scalars-v1 ($list (u64)) (cast (i32) (cast (u8) (slot (u64) 0))))
```

From the repository root with the pinned Lean toolchain:

```sh
lake build --wfail +Silmaril.Compiler.C.Compact.Scalar.Thms +tests.cerberus.CompactCScalars
lake env lean -DautoImplicit=false -DwarningAsError=true --run tests/cerberus/CompactCScalars.lean
lake env lean -DautoImplicit=false -DwarningAsError=true --run tests/cerberus/CompactCScalars.lean \
  --render tests/cerberus/compact-c-scalars/cast-unsigned.sexp
```

The wire ASTs are handwritten. The fixture runner evaluates them separately
from the frontend Ail parsed and typed from `cast.c`. The comparisons
establish value-level agreement on the listed inputs only. The scalar
dialect currently has no Ail recognizer that links the wire ASTs to those
parsed function bodies. [Fixture runner](../../../../tests/cerberus/CompactCScalars.lean) ·
[Cast source](../../../../tests/cerberus/compact-c-scalars/cast.c)

For the source fixtures the runner supplies the parsed and typed Ail to
`Functions.elaborate` with the Linux LP64 target and explicit freshness
(start 100, limit 100000, empty digest). The resulting Core observations
depend on the supplied `stdlib` and `impl` runtime bindings, including the
named conversion call `conv_loaded_int`. The wrapping witness uses the
captured SQLite `runtime.sexp` with SHA-256
`e5f04b906092c92595331d3176a2990beb797bfb0e12edc4326b07fb9454c27b`.
The field-cast diagnostic describes how changing the runtime can change
conversion results. [SQLite runtime capture](../../../../corpus/sqlite/semantic-inputs/3.54.1/default/x86_64/O2/global-version/runtime.sexp) ·
[Field-cast runtime diagnostic from #5526](https://github.com/hiloopai/silmaril-lean/blob/9c81fd1501b380547e9812506633763f6de766f5/tools/compiler-explorer/field-cast-runtime/README.md)

The runner executes the resulting Core procedure with typed parameter objects
allocated and stored through Core's concrete memory model. The named-array
case first executes its Core global initializer. These are bounded deterministic
observations with a 2000-step Core budget and the runner's first-choice policy.
The direct primitive checks call `Core.Dynamics.primitive` with explicit
operand values or type metadata from the successful elaboration.

The rejection fixtures require successful C frontend parsing and typing.
Diagnostics such as `unsupported: exact OCaml float_of_string translation
is not ported` report coverage gaps in the selected Lean Ail-to-Core port.
They make no C undefined behavior judgment.

## Evidence

| Claim | Evidence | Boundary |
| --- | --- | --- |
| In-range identity, unsigned residue, signed rejection, and successful results in their destination range | Kernel-checked `cast_inRange`, `cast_unsigned`, `cast_signed_rejected`, `Expr.eval_inRange` | Six integer types |
| Typed renaming and erasure | Kernel-checked `Expr.eval_rename` and `Expr.eval_erase` agree on the full evaluation outcome. The fixture shifts a slot around a different integer type and checks both an unsigned result and a signed refusal. | Scope-indexed integer expressions |
| Integer bounds | Executed Core's `ivmin` and `ivmax` for all six LP64 types. The compact range check accepts the twelve endpoints and rejects each immediate outside neighbor. | Concrete primitive and range checks |
| Successful expression evaluation agrees with C0 and preserves its environment | Kernel-checked `eval_toAil` on canonical generated Ail, with matching reads and sufficient fuel | A bridge to an arbitrary original frontend Ail node and a generic Core correspondence remain open |
| Integer values and boundary stops | Compact, frontend Ail/C0, and Core agree on a closed narrowing of 257, four unsigned inputs and four signed inputs. On two additional inputs (−129, 128), compact reports unsupported. C0 and Core with the captured SQLite runtime return 127 and −128. | Value-level observations on the listed inputs. [Unsigned wire](../../../../tests/cerberus/compact-c-scalars/cast-unsigned.sexp) · [Signed wire](../../../../tests/cerberus/compact-c-scalars/cast-signed.sexp) |
| Existing integer cast elaboration | Exact elaboration only. The upstream `cast-narrow`, `cast-sign-extend`, and `cast-nested` fixtures compare canonical Core file bindings and final freshness via [ElaborationOracle.lean](../../../../tests/cerberus/ElaborationOracle.lean). | Separate from the concrete scalar runs above. [Baseline Lean job](https://github.com/hiloopai/silmaril-lean/actions/runs/44468685417/job/135372823481) |
| Binary64 arithmetic and comparison | Executed `int scalar_compare(double x, double y) { return (x + y) == x; }` on raw binary64 input bits. `(2^53, 1)` returns 1 (nearest-even tie) and `(2^53, 2)` returns 0. `(-0, +0)` returns 1, and `(+∞, -∞)` and `(qNaN, 1)` return 0. | The [pinned Core backend](../../../../Silmaril/Cerberus/Floating/Defs.lean) models all real C types as binary64. Binary32, full C floating semantics, and generic float correspondence remain unproved. |
| Direct binary64 primitives | Addition preserves negative zero for `-0 + -0`, overflows two maximal finite operands to positive infinity, and produces NaN for opposite infinities. Direct `ivfromfloat` maps both zeros to 0 and truncates 2147483647.75 and −2147483648.75 to the signed-`int` endpoints. It also returns 2147483648 and −2147483649 as unbounded integers, which fail the compact `int` range check. NaN and both infinities produce the Core nonfinite conversion stop. | Direct execution on supplied bits. The primitive ignores the destination range and supplies no C cast definedness law. |
| Floating literals, explicit floating casts, and floating returns | The fixture runner checks the selected Lean port rejects a float literal in a comparison, casts in both directions between `double` and `int`, and a `double` return, each after frontend success. | Selected port coverage gaps |
| Named narrow string initializer and decay | Executed the initializer and getter for [`const char scalar_label[] = "AZ"`](../../../../tests/cerberus/compact-c-scalars/string.c). The returned pointer has the initializer's allocation ID and base address, and the three observed bytes are `[65, 90, 0]`. Direct Core `ivsizeof` on the actual types reports 3 bytes for the array including the terminator and 8 bytes for the getter's pointer type. | One witness following the [SQLite named-array precedent](https://github.com/hiloopai/silmaril-lean/actions/runs/44374262601/job/135049365210). Lexical decoding, typing, and general memory or lifetime behavior remain unproved. |
| Anonymous string literal object | The fixture runner checks the selected Lean port rejects a pointer return from a string literal after frontend success. | Selected port coverage gap |

## Flow bodies

`Scalar.semantics : Flow.Semantics Scalar.Decl Scalar.ErasedExpr Scalar.State
Scalar.Value Scalar.Stop` runs typed integer expressions in the shared
[Flow shell](../../../../Silmaril/Compiler/C/Flow/Defs.lean). A declaration
names its integer type. The initializer must produce a representable value
of that type, so conversions appear as explicit casts. State is a typed
array of initialized slots. Declarations append slots, and later
initializers can read them by index. Flow receives `Expr.erase` of a scoped
expression and checks the erased scope against the current slot types.
`Expr.eval_erase` relates that evaluator to the typed one for the same
slot reads. The `Expr.eval_flow` theorem gives the resulting Flow step
for a typed fill at the current entry within the limits. A representable
condition is true exactly when its integer value is nonzero.

Expressions and accessible scopes are capped at 256 nodes and 256 slots.
Flow's finite syntax orders evaluations and stops on an early return. This
adapter models normalized activations with append-only slots. It supports
bodies whose execution needs no lexical cleanup or storage shrinkage.
`observeSignedInt` reports fallthrough, propagates a stop, or checks a
returned value's signed-`int` type and representability.

The fixture initializes an `unsigned char` from an `int` slot holding 257,
then initializes an `int` from the new slot. The checked expression fill
reads that second declaration. The branch returns 1 and the sequence skips
a subsequent refused signed cast. Reaching that cast in a separate body
produces the explicit signed-range stop.

`body_run_agrees` uses `Flow.Body.run_agrees` to lift same-type cast
replacement through matched declaration lists and statements. Its local
`ErasedExpr.Rel.castSelf` rule requires enough expression depth for the inserted
cast. The result relates typed returns, fallthrough, final slot states, and
exact stops for all equal entries.

## Expression adapter

The [theorem header](../../../../Silmaril/Compiler/C/Compact/Scalar/Thms.lean)
exposes the following operations and conditions.

- `Expr scope ty` indexes an expression by its lexical scope and result
  type. A `Slot scope ty` contains an index and a proof that the index
  selects `ty` in that scope. `Slot.weaken` retains an index when later
  declarations extend the scope.
- A `Renaming source target` maps each source slot to a target slot of the
  same type. `Env.project` reads an `Env target` through that map.
  `Expr.eval_rename` equates evaluation of the renamed expression in the
  target environment and evaluation of the original expression in the
  projected environment, including stops. `Expr.defined_rename` transports
  the corresponding definedness condition.
- `ErasedExpr.admit scope expected tree` checks limits, literals, slots and
  the expected result and returns `Expr scope expected`. `admit_sound`
  proves that erasure recovers the input and its scope check succeeds.
- Type and scope compatibility are static. A template contract can require
  `Expr.defined env expr` on each allowed entry. `Expr.defined_cast` gives
  the operand success and destination representability obligations for a
  cast. Slot reads still check that a value is present and in range.
- `ErasedExpr.asSignedInt scope tree` checks for a signed-`int` result.
  A mismatched result produces a fragment refusal with
  `C0.Stop.unsupported`. `Expr.eval_toAil` uses the resulting
  `Expr scope .int`, a slot-to-symbol map, matching C0 reads and sufficient
  fuel. It relates successful evaluation to `C0.evalE` on the canonical
  Ail expression. `eval_result` also extracts the erased evaluation and
  unchanged slot state from a successful Flow expression step.

The shared expression adapter still needs to relate parent scope entries to Ail
symbols and C0 locals, enforce distinct live C0 object numbers, and relate
the original typed Ail expression to the canonical scalar shape. A Core
composition rule would additionally need runtime and freshness hypotheses and
a correspondence statement for the selected observation model.
