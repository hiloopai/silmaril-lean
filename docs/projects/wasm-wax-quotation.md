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
| `Silmaril.Wasm.Wax.Full.Quote.Tests` | pinned success, raw and multi-line literals, the failure classification |

## What it runs

Two existing entry points, composed; there is no second grammar, no second lowering, no
external executable and no fuel of its own:

1. `Silmaril.Wasm.Wax.Full.Pipeline.compile`, this repository's **Lean port of the pinned
   upstream pipeline** (`ocsigen/wax` v0.3.0), on the literal's UTF-8 bytes. Its stages are
   described in [full Wax](wasm-wax-full.md).
2. `Silmaril.Wasm.Binary.Core.Decode.decodeModule`, this repository's Core 3.0 binary reader,
   on the bytes phase 1 emits. Custom sections — including the `name` section the compiler
   writes — are skipped by that reader.

The resulting module is quoted by `Silmaril.Wasm.Binary.Quote.quoteModule`, the same quoting
the `wasm_module%` file quotation uses ([explicit Wasm module terms](wasm-quotation.md)). The
term is therefore a closed tree of `Silmaril.Wasm.Module` constructors: the Wax pipeline runs
at elaboration time only, the generated code neither parses nor compiles anything at run
time, and the kernel checks the term that results. `Tests` pins that an example quotation
depends on no axiom beyond `propext`.

Note the contrast in spelling with the neighbouring quotation: `wasm_module%` takes the
**path of a `.wasm` binary**, `wax_module%` takes **Wax source text**.

## What it accepts

Exactly the programs **both** phases accept. That is narrower than the language phase 1
targets: phase 1 may compile a program whose bytes the Core 3.0 reader of phase 2 then
rejects, and such a program has no module term here even though it compiled. So a successful
quotation is a statement about this composition — not about the Wax language, and not about
what `Pipeline.compile` alone accepts.

The composition targets the **full** pinned v0.3.0 language, not the
[Wax Core Fragment](wasm-wax.md) (`Silmaril.Wasm.Wax`). The fragment's
`"outside the Wax Core Fragment"` rejection
(`Silmaril.Wasm.Wax.Full.Fragment.Parse.parseViaFull`) is never a diagnostic here.

## Diagnostics

`Failure` has four kinds, because they place responsibility in different places. Only the
first is a verdict on the input, and it is **this Lean pipeline's** verdict.

| Kind | Meaning | Message |
| --- | --- | --- |
| `Failure.rejected` | the Lean Wax pipeline rejected the program: a parse error, a `-D` specialization error, a typing verdict, a refusal to emit an open `#[if(…)]` conditional in binary, a resolve or encode error. **No claim is made that the reference compiler agrees, or that the program is at fault** | `the Lean Wax pipeline rejected this module: …` |
| `Failure.unsupported` | a construct the named pipeline lane does not lower yet (`Pipeline.Error.unsupported`). The program may be good Wax that `wax` v0.3.0 compiles | `not lowered yet by this development's <lane> lane (the program may be valid Wax): …` |
| `Failure.invalidOutput` | the pipeline's **own target validator** rejected the output its lowering generated (`Pipeline.Error.invalid`, documented there as a lowering bug, so nothing invalid is written). A defect **here**, never a fault in the program | `this development's lowering produced output its own validator rejected: …` |
| `Failure.coreDecode` | a **Core 3.0 decoder rejection**: phase 1 emitted bytes and phase 2's reader refused them | `Core 3.0 decoder rejection on the emitted binary: …` |

`Failure.isInputRejection` is the predicate that separates the first from the other three.

`Failure.coreDecode` carries `decodeModule`'s untyped `String`, passed through verbatim, so
the kind itself is not a diagnosis. Bytes using an extended proposal outside the Core 3.0
profile are one cause — the only one observed on the corpus below — but a malformed encoding
or a limit of the reader would land in the same constructor, and it does not distinguish them.

### The classification is partly a heuristic

`Pipeline.classify` decides between a typing verdict and an unimplemented construct by
**reading the stage's message text** (phrases like `"not lowered yet"`), and the lane a
`Failure.unsupported` names comes from that same reading. `Failure.ofPipeline` inherits this:
it maps constructors faithfully, but the `rejected`/`unsupported` boundary is only as good as
that upstream heuristic. It is a useful label, not a proof, and a reworded stage message can
move a failure between those two kinds. `Tests` therefore pins the constructor mapping
separately from the wording of any one message.

### Options

The notation uses the pinned upstream defaults: no `-D` bindings and no `-X` features, so both
extended feature proposals (`custom-descriptors`, `compact-import-section`) are off, and a
module whose `#[if(…)]` conditionals are left open is refused for binary output. `quoted`
takes the option record, so the pure function can be exercised with others; the notation
itself does not spell them.

### Where the kinds show up

Run over the 672 Wax sources of `tests/wax-full/` (many of which are intentional rejections),
`quoted` returns a module for 220, a rejection by this pipeline for 403, a lane limit for 5
(all in `text/cond/owner/`, conditional configurations the module lane does not decide), and a
Core 3.0 decoder rejection for 44. No `Failure.invalidOutput` occurs, as expected for a kind
reachable only from a lowering defect.

The 44 decoder rejections are worth reading as the untyped messages they are, rather than as
one diagnosis:

| Count | Message |
| --- | --- |
| 20 | `decoder: bad composite type` |
| 10 | `decoder: opcode 0x6 outside the profile` |
| 6 | `decoder: limits flags 0x3 outside the profile` |
| 2 | `decoder: import … has an unsupported kind` |
| 2 | `decoder: heap type index out of range` |
| 1 each | `decoder: opcode 0xfe outside the profile`, `decoder: opcode 0xFC 19 outside the profile`, `decoder: limits flags 0x9 outside the profile`, `decoder: limits flags 0x7 outside the profile` |

Only the 20 that say `outside the profile` name a profile boundary themselves: the legacy
exception-handling opcode `0x6`, shared memory limit flags, the `0xfe` atomic prefix and wide
arithmetic `0xFC 19`. The other 24 say `bad composite type`, `unsupported kind` or
`heap type index out of range` — the stack-switching and handler cases among them — and those
messages do not state a profile boundary. This topic reports them as the reader gave them and
does not diagnose them further.

That sweep is a measurement of the current state on this corpus. It is not a pinned test and
not a claim about other inputs.

## Claims

Quotation claims no theorem. It asserts neither that the reference compiler agrees on an input
nor that a quoted module is valid: it is this Lean port's own answer, quoted.
`Silmaril.Wasm.Binary.Quote.Agreement` is the opt-in place where a decoding equation about an
explicit module term is proved in the kernel; relating a quoted module back to Wax source text
would need a theorem about the pipeline, which this topic does not state.

## Checking it

```sh
lake build --wfail +Silmaril.Wasm.Wax.Full.Quote.Elab +Silmaril.Wasm.Wax.Full.Quote.Tests
```

Both targets are in `CHECK_TARGETS`. The tests read no file and run no executable; every
source in them is a Lean string literal.
