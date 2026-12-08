# WebAssembly modules written in Wax syntax

`wax_module%` is an **opt-in Lean term quotation**: a string literal holding Wax source text
elaborates to an explicit `Silmaril.Wasm.Module` term.

```lean
module
public import Silmaril.Wasm.Wax.Full.Quote.Elab

def add : Silmaril.Wasm.Module := wax_module%
  r#"#[export = "add"]
     fn add(x: i32, y: i32) -> i32 { x + y; }
  "#
```

Nothing in the library imports the quotation, and the Wax parser, compiler, Wasm writer and
core module AST are unchanged by it. The topic is three modules:

| Module | Contents |
| --- | --- |
| `Silmaril.Wasm.Wax.Full.Quote.Defs` | the pure contract: `quoted`, and the `Failure` classification |
| `Silmaril.Wasm.Wax.Full.Quote.Elab` | the `wax_module%` term elaborator; nothing but a call to `quoted` |
| `Silmaril.Wasm.Wax.Full.Quote.Tests` | pinned success, raw and multi-line literals, the three diagnostics |

## What it runs

Two production entry points, composed; there is no second grammar, no second lowering, no
external executable and no fuel of its own:

1. `Silmaril.Wasm.Wax.Full.Pipeline.compile`, the full-language pipeline that `wax` 0.3.0's
   `src/bin/main.ml` drives ([full Wax](wasm-wax-full.md)), on the literal's UTF-8 bytes. The
   accepted language is exactly what that pipeline accepts: a change there changes this
   quotation with it.
2. `Silmaril.Wasm.Binary.Core.Decode.decodeModule`, the repository's Core 3.0 binary reader,
   on the bytes the pipeline emits. Custom sections — including the `name` section the
   compiler writes — are skipped by that reader.

The resulting module is quoted by `Silmaril.Wasm.Binary.Quote.quoteModule`, the same quoting
the `wasm_module%` file quotation uses ([explicit Wasm module terms](wasm-quotation.md)). The
term is therefore a closed tree of `Silmaril.Wasm.Module` constructors: the Wax compiler runs
at elaboration time only, the generated code neither parses nor compiles anything at run
time, and the kernel checks the term that results. `Tests` pins that an example quotation
depends on no axiom beyond `propext`.

Note the contrast in spelling with the neighbouring quotation: `wasm_module%` takes the
**path of a `.wasm` binary**, `wax_module%` takes **Wax source text**.

This targets the **full** pinned v0.3.0 language, not the
[Wax Core Fragment](wasm-wax.md) (`Silmaril.Wasm.Wax`). The fragment's
`"outside the Wax Core Fragment"` rejection
(`Silmaril.Wasm.Wax.Full.Fragment.Parse.parseViaFull`) is never a diagnostic here.

## The string literal

The argument is an ordinary Lean string literal, so every spelling Lean offers works and means
the same thing: escapes (`"\n"`), **raw** literals (`r"…"` and `r#"…"#`, which need no
escaping for Wax's own `"` and `\`) and literals spanning **several lines**. Since Wax source
is normally multi-line and contains `"` in attributes, `r#"…"#` is the spelling to reach for.
Leading indentation inside the literal is immaterial to Wax; `Tests` pins that the indented
raw form and the escaped one give the same module.

## Diagnostics

`Failure` separates three kinds, because only the first blames the program.

| Kind | Meaning | Message |
| --- | --- | --- |
| `Failure.rejected` | an **ordinary Wax compile diagnostic**: a parse error, a `-D` specialization error, a type error, a refusal to emit an open `#[if(…)]` conditional in binary, a resolution or encoding error. The reference compiler is expected to reject it too; the [conformance corpus](wasm-wax-conformance.md) checks that agreement on its own cases, and the quotation states nothing beyond the pinned pipeline's verdict | `Wax rejects this module: …` |
| `Failure.unsupported` | a **coverage limit of this development**: a construct the named pipeline lane does not lower yet (`Pipeline.Error.unsupported`). The program may be good Wax that `wax` 0.3.0 compiles | `not lowered yet by this development's <lane> lane (the program may be valid Wax): …` |
| `Failure.beyondCore` | a **Core versus extended target limit**: the pipeline emitted bytes, but they are outside the Core 3.0 profile this repository decodes into `Silmaril.Wasm.Module`, so there is no module term | `the emitted binary is outside the Core 3.0 module representation: …` |

`Failure.isCoverageLimit` is the predicate that separates the last two from the first, so a
caller can report "we do not cover this" apart from "this program is wrong".

Options are `wax`'s own defaults: no `-D` bindings and no `-X` features, so both extended
feature proposals (`custom-descriptors`, `compact-import-section`) are off, and a module whose
`#[if(…)]` conditionals are left open is refused for binary output exactly as upstream refuses
it. `quoted` takes the option record, so the pure function can be exercised with others; the
notation itself does not spell them.

### Where the extended target shows up

Run over the 672 Wax sources of `tests/wax-full/` (many of which are intentional rejections),
`quoted` returns a module for 220, an ordinary rejection for 403, a lane limit for 5 (all in
`text/cond/owner/`, conditional configurations the module lane does not decide), and a
Core-versus-extended limit for 44. Those 44 are the extended Wasm proposals: stack switching
(`cont` composite types), threads (shared memory limits, the `0xfe` atomic prefix), wide
arithmetic (`0xFC 19`) and the legacy exception-handling opcodes (`0x6`). That sweep is a
measurement of the current state, not a pinned test.

## Claims

Quotation claims no theorem. It asserts neither that the reference compiler agrees on this
input nor that the module is valid: it is the pinned pipeline's own answer, quoted.
`Silmaril.Wasm.Binary.Quote.Agreement` is the opt-in place where a decoding equation about an
explicit module term is proved in the kernel; relating a quoted module back to Wax source
text would need a theorem about the pipeline, which this topic does not state.

## Checking it

```sh
lake build --wfail +Silmaril.Wasm.Wax.Full.Quote.Elab +Silmaril.Wasm.Wax.Full.Quote.Tests
```

Both targets are in `CHECK_TARGETS`. The tests read no file and run no executable; every
source in them is a Lean string literal.
