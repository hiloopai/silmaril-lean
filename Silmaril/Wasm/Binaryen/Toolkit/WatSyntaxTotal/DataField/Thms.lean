module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.DataField.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.MemoryGlobal.Thms
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.DataField.Readback

/-! # Read-back of data segments

Two levels, kept apart.

* **S-expression read-back, for arbitrary bytes.**
  * `i32ConstData_inverse`: the data field of a passive or `i32.const`-offset segment is read
    back by `parseData?`. The payload is a string atom holding the raw bytes, so there is no
    condition on them.
  * `parseFields_cons_data`, `data_inverse_append`: one `parseFields?` step and the data-list
    step.
  * `typeImportsMemoriesGlobalsDataModule_syntax_readback`: the canonical tree of a whole module
    with types, imports, `i32` memories, `i32` globals and such segments is read back by
    `parseSupported?`.
* **Text read-back, with an explicit printable-byte premise.**
  * `numericTypeImportsMemoriesGlobalsData_text_roundtrip` and `…_canonicalReadback` go module,
    tree, text, tree, module. They assume `PrintableData` for every segment, the data part of
    `WatProfile` (`numericTypeImportsMemoriesGlobalsData_profile`): the lexical read-back
    `renderModule_exec_total` is proved only for printable literal bytes. The executable
    renderer escapes other bytes, but no theorem here covers that path.

Active offsets are restricted to one `i32.const`. The memory index is not checked against the
module's memories: these are read-back statements, not Wasm validation.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding.Wat

/-- **S-expression inverse** of a passive or `i32.const`-offset data field, for every byte
string. -/
theorem i32ConstData_inverse {d : Data} (h : I32ConstData d) : DataInverse d :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.i32ConstData_inverse h

/-- One `parseFields?` dispatcher step on a `data` field. -/
theorem parseFields_cons_data {y : Text.SExp} {ys : List Text.SExp} {d : Data}
    {m : Wasm.Module}
    (hy : ∃ zs, Formats.SExpEncoding.toList? y = some (.atom (.sym "data") :: zs))
    (hd : Wat.parseData? y = some d) (hm : Wat.parseFields? ys = some m) :
    Wat.parseFields? (y :: ys) = some { m with data := d :: m.data } :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.parseFields?_cons_data hy hd hm

/-- **Generic data-list step.** Segments whose inverse holds are dispatched in order over any
tail `parseFields?` has already read. -/
theorem data_inverse_append {dss : List Data} (h : ∀ d ∈ dss, DataInverse d)
    {rest : List Text.SExp} {m : Wasm.Module} (hm : Wat.parseFields? rest = some m) :
    ∃ vs, dss.mapM dataSyntax? = some vs ∧
      Wat.parseFields? (vs ++ rest) = some { m with data := dss ++ m.data } :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.data_inverse_append h hm

/-- **Production dispatch and S-expression read-back** of the whole module. No condition on the
data bytes. -/
theorem typeImportsMemoriesGlobalsDataModule_syntax_readback {ds : List NumericDecl}
    {ims : List Import} {ms : List MemoryType} {gs : List Global} {dss : List Data}
    (hd : ∀ d ∈ ds, NumericDeclOK d) (hi : ∀ im ∈ ims, NumericImportOK ds.length im)
    (hm : ∀ mt ∈ ms, mt.address = .i32) (hg : ∀ g ∈ gs, I32ConstGlobal g)
    (hv : ∀ d ∈ dss, I32ConstData d) :
    ∃ x, moduleSyntax? (typeImportsMemoriesGlobalsDataModule ds ims ms gs dss) = some x ∧
      Wat.parseSupported? x = some (typeImportsMemoriesGlobalsDataModule ds ims ms gs dss) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.typeImportsMemoriesGlobalsDataModule_syntax_readback
    hd hi hm hg hv

/-- Canonical-tree parser completeness on the subprofile (S-expression level). -/
theorem numericTypeImportsMemoriesGlobalsData_parserComplete :
    CanonicalTreeParserComplete NumericTypeImportsMemoriesGlobalsData :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericTypeImportsMemoriesGlobalsData_parserComplete

/-- The subprofile with printable data bytes is in the renderer profile. -/
theorem numericTypeImportsMemoriesGlobalsData_profile {m : Wasm.Module}
    (h : NumericTypeImportsMemoriesGlobalsData m) (hp : ∀ d ∈ m.data, PrintableData d) :
    WatProfile m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericTypeImportsMemoriesGlobalsData_profile h hp

/-- **Text round trip with every stage named**, under the printable-byte premise. -/
theorem numericTypeImportsMemoriesGlobalsData_text_roundtrip {m : Wasm.Module}
    (h : NumericTypeImportsMemoriesGlobalsData m) (hp : ∀ d ∈ m.data, PrintableData d) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      sexpWatFullExec? .core3 text = some x ∧ Wat.parseSupported? x = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.dataSubprofile_text_roundtrip h hp

/-- **Text round trip**, under the printable-byte premise. -/
theorem numericTypeImportsMemoriesGlobalsData_canonicalReadback {m : Wasm.Module}
    (h : NumericTypeImportsMemoriesGlobalsData m) (hp : ∀ d ∈ m.data, PrintableData d) :
    canonicalReadback? m = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.dataSubprofile_canonicalReadback h hp

/-- `MemoryGlobal`'s subprofile is the case with no data segments. -/
theorem numericTypeImportsMemoriesGlobalsData_of_memoriesGlobals {m : Wasm.Module}
    (h : NumericTypeImportsMemoriesGlobals m) : NumericTypeImportsMemoriesGlobalsData m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.dataSubprofile_of_memoriesGlobals h

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
