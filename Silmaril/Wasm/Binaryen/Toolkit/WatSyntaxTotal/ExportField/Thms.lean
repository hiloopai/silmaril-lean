module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ExportField.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Thms
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ExportField.Readback

/-! # Production inverse of export fields

* `export_inverse`: on a `NameOK` name and a function, memory or global export,
  `exportSyntax?` succeeds and `Wat.parseExport?` reads its tree back exactly, with the `export`
  head the dispatcher keys on;
* `parseFields_cons_export` and `exports_inverse_append`: one `parseFields?` step on an `export`
  field, and a generic exports-list step over any already-parsed tail.

Tag and table exports are rendered by `exportSyntax?` but not accepted by `parseExport?`, so they
are outside `ExportKindOK`. This header proves the field inverse and its dispatch step only: no
module composition and no validation claim (export indices are not checked against the module).
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text

/-- **Standalone production inverse** of an export field. -/
theorem export_inverse {e : Export} (hn : NameOK e.name) (hk : ExportKindOK e.index) :
    ExportInverse e :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.export_inverse hn hk

/-- One `parseFields?` dispatcher step on an `export` field. -/
theorem parseFields_cons_export {y : Text.SExp} {ys : List Text.SExp} {e : Export}
    {m : Wasm.Module}
    (hy : ∃ zs, Formats.SExpEncoding.toList? y = some (.atom (.sym "export") :: zs))
    (he : Wat.parseExport? y = some e) (hm : Wat.parseFields? ys = some m) :
    Wat.parseFields? (y :: ys) = some { m with exports := e :: m.exports } :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.parseFields?_cons_export hy he hm

/-- **Generic exports-list step.** Exports whose production inverse holds are dispatched in
order over any tail `parseFields?` has already read. -/
theorem exports_inverse_append {es : List Export} (h : ∀ e ∈ es, ExportInverse e)
    {rest : List Text.SExp} {m : Wasm.Module} (hm : Wat.parseFields? rest = some m) :
    ∃ vs, es.mapM exportSyntax? = some vs ∧
      Wat.parseFields? (vs ++ rest) = some { m with exports := es ++ m.exports } :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.exports_inverse_append h hm

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
