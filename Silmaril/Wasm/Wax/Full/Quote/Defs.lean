module

public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
public import Silmaril.Wasm.Binary.Core.Decode

@[expose] public section

/-! # Quoting a WebAssembly module written in Wax v0.3.0 syntax: the pure contract

`quoted` is the whole meaning of the `wax_module%` term quotation
(`Silmaril.Wasm.Wax.Full.Quote.Elab`): Wax source text in, and out either the module the Core
3.0 decoder reads from the binary this repository's Wax pipeline emits, or a classified
`Failure`. The elaborator adds no behaviour of its own, so this is the function to read and to
test.

It composes two existing entry points and introduces neither a second grammar nor a second
lowering, no external executable, and no fuel of its own:

1. `Silmaril.Wasm.Wax.Full.Pipeline.compile`, this repository's **Lean port of the pinned
   upstream pipeline** (`ocsigen/wax` v0.3.0), on the literal's UTF-8 bytes. Its stages are
   described in `docs/projects/wasm-wax-full.md`.
2. `Silmaril.Wasm.Binary.Core.Decode.decodeModule`, this repository's Core 3.0 binary reader,
   on the bytes phase 1 emits. Custom sections — including the `name` section the compiler
   writes — are skipped by that reader.

## What this quotation accepts

Exactly the programs **both** phases accept. That is narrower than the language phase 1
targets: phase 1 may compile a program whose bytes the Core 3.0 reader of phase 2 then
rejects, and such a program has no module term here even though it compiled. So "`quoted`
succeeded" is a statement about this composition, not about the Wax language, and not about
what `Pipeline.compile` alone accepts.

This composition targets the **full** pinned language, not the `Silmaril.Wasm.Wax` **Wax Core
Fragment**: the fragment's `"outside the Wax Core Fragment"` rejection
(`Silmaril.Wasm.Wax.Full.Fragment.Parse.parseViaFull`) is never a diagnostic here.

## The four kinds of failure

Only the first is a verdict on the input, and it is **this Lean pipeline's** verdict:

* `Failure.rejected` — the Lean Wax pipeline rejected the program: a parse error, a `-D`
  specialization error, a typing verdict, a refusal to emit an open `#[if(…)]` conditional in
  binary output, a resolution or encoding error. Nothing here claims the reference compiler
  agrees, nor that the program is at fault; agreement with `wax` v0.3.0 is a separate question,
  measured on its own cases by `docs/projects/wasm-wax-conformance.md`.
* `Failure.unsupported` — a construct the named pipeline lane does not lower yet
  (`Pipeline.Error.unsupported`). The program may be good Wax that `wax` v0.3.0 compiles.
* `Failure.invalidOutput` — the pipeline's own target validator rejected the output the
  lowering generated (`Pipeline.Error.invalid`, documented there as a lowering bug, so nothing
  invalid is written). This is a defect **here**, never a fault in the program, and it is why
  it must not be folded into `rejected`.
* `Failure.coreDecode` — a **Core 3.0 decoder rejection**: phase 1 emitted bytes and phase 2's
  reader refused them. Its message is `decodeModule`'s untyped `String`, passed through
  verbatim, so this kind is not a diagnosis. Bytes using an extended proposal outside the Core
  3.0 profile are one cause, and some of the reader's messages say exactly that; others say
  only `"bad composite type"` or `"heap type index out of range"`, which state no profile
  boundary. A malformed encoding or a limit of the reader would land here too, and this
  constructor does not distinguish any of them. The guide's corpus sweep lists the messages
  actually seen.

`Failure.isInputRejection` is the predicate that separates the first from the other three.

Both `rejected` and `unsupported` inherit `Pipeline.classify`, which decides between a typing
verdict and an unimplemented construct by **reading the stage's message text**
(`Pipeline.Error.classify`, a documented heuristic over phrases like `"not lowered yet"`). The
owner a `Failure.unsupported` carries comes from that same reading. It is a useful label, not
a proof: a reworded stage message can move a failure between these two kinds, which is why
`Tests` pins the mapping `Pipeline.Error → Failure` on constructors separately from the wording
of any one message.

Quotation claims no theorem: neither that the reference compiler agrees on an input, nor that
a quoted module is valid. `Silmaril.Wasm.Binary.Quote.Agreement` is the opt-in place where a
decoding equation about an explicit module term is proved in the kernel.

A Silmaril addition.
-/

namespace Silmaril.Wasm.Wax.Full.Quote

/-- Why `wax_module%` produced no module term. Four kinds, because they place responsibility
in three different places: on the input as this pipeline reads it, on this development, or on
nothing yet diagnosed. -/
inductive Failure where
  /-- This repository's Lean Wax pipeline rejected the program. Not a claim that the reference
  compiler agrees, nor that the program is at fault. -/
  | rejected (message : String)
  /-- A construct the named pipeline lane does not lower yet: a limit of this formalization,
  not a verdict on the program. The owner is read off the stage's message. -/
  | unsupported (owner : String) (message : String)
  /-- The pipeline's own target validator rejected the output its lowering generated: a defect
  in this development, never a fault in the program. -/
  | invalidOutput (message : String)
  /-- The Core 3.0 decoder rejected the emitted binary. The message is the reader's untyped
  `String`; extended bytes outside the profile are one cause among others. -/
  | coreDecode (message : String)
  deriving Repr, DecidableEq, Inhabited

namespace Failure

/-- Classify a pipeline error, constructor by constructor. `unsupported` and `invalid` keep
their own meaning; the remaining constructors are rejections of the input by this pipeline.

Note that `Pipeline.classify` already chose between `typing` and `unsupported` by reading the
stage's message, so the `rejected`/`unsupported` boundary is inherited from that heuristic
rather than established here. -/
def ofPipeline : Pipeline.Error → Failure
  | .unsupported owner message => .unsupported owner message
  | .invalid message => .invalidOutput message
  | e => .rejected e.message

/-- The diagnostic text, which names which of the four kinds it is. -/
def message : Failure → String
  | .rejected m => s!"the Lean Wax pipeline rejected this module: {m}"
  | .unsupported owner m =>
    s!"not lowered yet by this development's {owner} lane (the program may be valid Wax): {m}"
  | .invalidOutput m =>
    s!"this development's lowering produced output its own validator rejected: {m}"
  | .coreDecode m => s!"Core 3.0 decoder rejection on the emitted binary: {m}"

/-- `true` exactly for `rejected`, the one kind that is this pipeline's verdict on the input.
The other three record something that happened after the input was accepted: a lane that does
not lower a construct, output this development's own validator rejected, or bytes its Core 3.0
reader rejected. None of those is a judgement about the program. -/
def isInputRejection : Failure → Bool
  | .rejected _ => true
  | .unsupported _ _ | .invalidOutput _ | .coreDecode _ => false

end Failure

/-- **Wax source text → the module the Core 3.0 decoder reads from the binary this
repository's Wax pipeline emits**, or a classified `Failure`. Options default to the pinned
upstream defaults: no `-D` bindings and no `-X` features, so both extended feature proposals
(`custom-descriptors`, `compact-import-section`) are off. -/
def quoted (src : String) (options : Options := {}) :
    Except Failure Silmaril.Wasm.Module := do
  let bytes ← (Pipeline.compile options src.toUTF8).mapError Failure.ofPipeline
  (Silmaril.Wasm.Binary.Core.Decode.decodeModule bytes).mapError Failure.coreDecode

end Silmaril.Wasm.Wax.Full.Quote
