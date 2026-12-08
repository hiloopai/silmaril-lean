module

public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
public import Silmaril.Wasm.Binary.Core.Decode

@[expose] public section

/-! # Quoting a WebAssembly module written in Wax v0.3.0 syntax: the pure contract

`quoted` is the whole meaning of the `wax_module%` term quotation
(`Silmaril.Wasm.Wax.Full.Quote.Elab`): Wax source text in, the Core module the pinned
compiler's binary encodes out, or a classified `Failure`. The elaborator adds no behaviour of
its own, so this is the function to read and to test.

It composes two production entry points and introduces neither a second grammar nor a second
lowering, and no fuel of its own:

* `Silmaril.Wasm.Wax.Full.Pipeline.compile`, the full-language pipeline that `wax` 0.3.0's
  `src/bin/main.ml` drives (`docs/projects/wasm-wax-full.md`). The accepted language is exactly
  what that pipeline accepts; a change there changes this quotation with it.
* `Silmaril.Wasm.Binary.Core.Decode.decodeModule`, the repository's Core 3.0 binary reader,
  on the bytes the pipeline emits. Custom sections — including the `name` section the compiler
  writes — are skipped by that reader.

This targets the **full** pinned language, not the `Silmaril.Wasm.Wax` **Wax Core Fragment**:
the fragment's `"outside the Wax Core Fragment"` rejection
(`Silmaril.Wasm.Wax.Full.Fragment.Parse.parseViaFull`) is never a diagnostic here, and
`Failure.beyondCore` below is about the *Wasm* target, not about the Wax source subset.

## The three kinds of failure

They must not be confused, because only the first blames the program:

* `Failure.rejected` — an **ordinary Wax compile diagnostic**. The pinned compiler rejects
  this program: a parse error, a `-D` specialization error, a type error, a refusal to emit
  (an open `#[if(…)]` conditional in binary output), a resolution or encoding error. The
  reference compiler is expected to reject it too; the conformance corpus checks that
  agreement on its own cases (`docs/projects/wasm-wax-conformance.md`), and this quotation
  states nothing beyond the pinned pipeline's verdict.
* `Failure.unsupported` — a **coverage limit of this development**, carrying the pipeline lane
  that owns the construct (`Pipeline.Error.unsupported`). The program may be good Wax that
  `wax` 0.3.0 compiles; this says only that a lane does not lower it yet.
* `Failure.beyondCore` — a **Core versus extended target limit**. The pipeline emitted bytes,
  but they are outside the Core 3.0 module representation this repository decodes into
  `Silmaril.Wasm.Module`, so there is no module term to produce.

Quotation claims no theorem: neither that the reference compiler agrees on this input, nor
that the module is valid. `Silmaril.Wasm.Binary.Quote.Agreement` is the opt-in place where a
decoding equation about an explicit module term is proved in the kernel.

A Silmaril addition.
-/

namespace Silmaril.Wasm.Wax.Full.Quote

/-- Why `wax_module%` produced no module term. -/
inductive Failure where
  /-- The pinned Wax compiler rejects the program, as `wax` 0.3.0 does. -/
  | rejected (message : String)
  /-- A construct the named pipeline lane does not lower yet: a limit of this formalization,
  not a verdict on the program. -/
  | unsupported (owner : String) (message : String)
  /-- The emitted binary is outside the Core 3.0 Wasm module representation. -/
  | beyondCore (message : String)
  deriving Repr, DecidableEq, Inhabited

namespace Failure

/-- Classify a pipeline error. `Pipeline.Error.unsupported` is the one constructor marking a
construct a stage does not implement yet; every other one is a rejection of the program. -/
def ofPipeline : Pipeline.Error → Failure
  | .unsupported owner message => .unsupported owner message
  | e => .rejected e.message

/-- The diagnostic text, which names which of the three kinds it is. -/
def message : Failure → String
  | .rejected m => s!"Wax rejects this module: {m}"
  | .unsupported owner m =>
    s!"not lowered yet by this development's {owner} lane (the program may be valid Wax): {m}"
  | .beyondCore m =>
    s!"the emitted binary is outside the Core 3.0 module representation: {m}"

/-- `true` for the kinds that record a limit of this development rather than a fault in the
program, so a caller can report them apart from a rejection. -/
def isCoverageLimit : Failure → Bool
  | .rejected _ => false
  | .unsupported _ _ | .beyondCore _ => true

end Failure

/-- **Wax source text → the Core module its compiled binary encodes.** Options default to
`wax`'s own: no `-D` bindings and no `-X` features, so both extended feature proposals
(`custom-descriptors`, `compact-import-section`) are off. -/
def quoted (src : String) (options : Options := {}) :
    Except Failure Silmaril.Wasm.Module := do
  let bytes ← (Pipeline.compile options src.toUTF8).mapError Failure.ofPipeline
  (Silmaril.Wasm.Binary.Core.Decode.decodeModule bytes).mapError Failure.beyondCore

end Silmaril.Wasm.Wax.Full.Quote
