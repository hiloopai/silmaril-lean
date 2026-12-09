module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatParse

@[expose] public section

/-! # Export fields: the production inverse

`ExportInverse e` is the production inverse of one export field. `ExportKindOK` names the export
kinds that the production parser `parseExport?` reads back: function, memory and global exports.
The renderer `exportSyntax?` also prints tag and table exports, which `parseExport?` does not
accept, so they are outside the domain. No module composition and no validation claim is made
here.
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm

/-- Export kinds that `parseExport?` reads back. -/
def ExportKindOK : ExternIdx → Prop
  | .func _ | .memory _ | .global _ => True
  | .tag _ | .table _ => False

/-- The production inverse of one export field: `exportSyntax?` succeeds, `parseExport?` reads
its tree back, and the tree has the `export` head that `parseFields?` dispatches on. -/
def ExportInverse (e : Export) : Prop :=
  ∃ y, exportSyntax? e = some y ∧ parseExport? y = some e ∧
    ∃ ys, Formats.SExpEncoding.toList? y = some (.atom (.sym "export") :: ys)

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
