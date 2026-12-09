module

public import Silmaril.Wasm.Wax.Full.Quote.Defs
public import Silmaril.Wasm.Binary.Quote.Defs
public meta import Silmaril.Wasm.Wax.Full.Quote.Defs
public meta import Silmaril.Wasm.Binary.Quote.Defs
public meta import Lean.Elab.Term

/-! # `wax_module%`: a WebAssembly module written in Wax v0.3.0 syntax

An **opt-in** term quotation. Nothing in the library imports this module, and no Wax parser,
compiler, Wasm writer or core AST changed to support it.

```lean
module
public import Silmaril.Wasm.Wax.Full.Quote.Elab

def add : Silmaril.Wasm.Module := wax_module%
  r#"#[export = "add"]
     fn add(x: i32, y: i32) -> i32 { x + y; }
  "#
```

`Silmaril.Wasm.Wax.Full.Quote.quoted` is the whole meaning of the notation; read its module
documentation for the contract, for what the composition accepts, and for the four kinds of
diagnostic. This module only turns its `Except Failure Silmaril.Wasm.Module` into a term or an
error message.

The quoted term is a closed tree of `Silmaril.Wasm.Module` constructors, built by
`Silmaril.Wasm.Binary.Quote.quoteModule` — the same quoting the `wasm_module%` file quotation
uses (`docs/projects/wasm-quotation.md`). The Wax pipeline therefore runs at elaboration time
only: the generated code neither parses nor compiles anything at run time, and the kernel
checks the term that results. Note the contrast in spelling: `wasm_module%` takes the **path
of a `.wasm` binary**, while `wax_module%` takes **Wax source text**.

## The string literal

The argument is an ordinary Lean string literal, so every spelling Lean offers works and means
the same thing: escapes (`"\n"`), **raw** literals (`r"…"`, `r#"…"#`, which need no escaping
for Wax's own `"` and `\`) and literals spanning **several lines**. The text is encoded as
UTF-8 and handed to the pipeline's byte entry point, whose own strict UTF-8 decoding applies.
Since Wax source is normally multi-line, `r#"…"#` is the spelling to reach for.

A Silmaril addition.
-/

public meta section

namespace Silmaril.Wasm.Wax.Full.Quote

open Lean Elab Term

/-- `wax_module% "fn f() -> i32 { 1; }"` elaborates to an explicit `Silmaril.Wasm.Module`:
the module this repository's Core 3.0 decoder reads from the binary its Wax pipeline emits for
that source text, under the pinned upstream default options. Raw and multi-line string
literals are accepted. A failure is reported at the literal, saying which of the four kinds it
is — whether the Lean pipeline rejected the program, a lane does not lower it yet, this
development's own validator rejected the generated output, or the Core 3.0 decoder rejected
the emitted binary (`Failure`). -/
elab "wax_module% " src:str : term => withRef src do
  match quoted src.getString with
  | .ok m => return Silmaril.Wasm.Binary.Quote.quoteModule m
  | .error failure => throwError "wax_module%: {failure.message}"

end Silmaril.Wasm.Wax.Full.Quote
