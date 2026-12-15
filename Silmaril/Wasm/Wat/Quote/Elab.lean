module

public import Silmaril.Prelude.Bytes.Defs
public import Silmaril.Wasm.Modules
public meta import Silmaril.Wasm.Binary.Quote.Defs
public meta import Silmaril.Wasm.Tools.Parse.Defs
public meta import Lean.Elab.Term

/-! # Core 3 WAT source literals

`wat%` has one target, raw `Wasm.Module`, even without an expected type. The executable
source parser resolves names and abbreviations. It retains no source spans or custom
sections. Validation is separate. The generated term contains no parser call.

Keep `wat3!` for its diagnostics and wider coverage of typed inline element lists.
An explicit table and active element segment can preserve the element's own reference type
and the table's address width. See `Wat.Quote.Tests` for an equality checked by Lean.
-/

public meta section

namespace Silmaril.Wasm.Wat.Quote

open Lean

/-- Quote the module returned by `Tools.Parse.textModule`. Its errors have no inner span,
so the diagnostic points at the entire literal. Raw multiline strings work verbatim. -/
elab "wat% " src:term:max : term => withRef src do
  let some source := src.raw.isStrLit?
    | throwError "wat%: expected a string literal. For dynamic input use Tools.Parse.textModule."
  match Tools.Parse.textModule source with
  | .ok m => return Binary.Quote.quoteModule m
  | .error e => throwError "wat%: {e.message}"

end Silmaril.Wasm.Wat.Quote
