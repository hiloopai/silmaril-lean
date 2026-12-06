module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ExportField.Thms
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback

/-! # Export field inverse: witnesses

Kernel-checked inverses for a function, a memory and a global export; `#guard` pins the exact
rendered text of each field and its parse, and that a table export, which the renderer prints,
is rejected by the parser (it is outside `ExportKindOK`). -/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.ExportFieldExample

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

def runExport : Export := ⟨"run", .func ⟨⟨1, by decide⟩⟩⟩
def memExport : Export := ⟨"memory", .memory ⟨⟨0, by decide⟩⟩⟩
def counterExport : Export := ⟨"counter", .global ⟨⟨2, by decide⟩⟩⟩
def tableExport : Export := ⟨"table", .table ⟨⟨0, by decide⟩⟩⟩

theorem runExport_inverse : ExportInverse runExport := export_inverse (by decide) trivial
theorem memExport_inverse : ExportInverse memExport := export_inverse (by decide) trivial
theorem counterExport_inverse : ExportInverse counterExport :=
  export_inverse (by decide) trivial

/-- The three exports, in order, over an empty tail. -/
theorem exports_dispatch :
    ∃ vs, [runExport, memExport, counterExport].mapM exportSyntax? = some vs ∧
      Wat.parseFields? vs = some { exports := [runExport, memExport, counterExport] } := by
  obtain ⟨vs, hvs, hp⟩ := exports_inverse_append (es := [runExport, memExport, counterExport])
    (by
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact runExport_inverse
      rcases List.mem_cons.mp he with rfl | he
      · exact memExport_inverse
      rcases List.mem_cons.mp he with rfl | he
      · exact counterExport_inverse
      simp at he)
    (rfl : Wat.parseFields? [] = some ({} : Wasm.Module))
  exact ⟨vs, hvs, by simpa using hp⟩

/- Executable pins. -/
#guard (exportSyntax? runExport).bind
    (fun x => Binaryen.Toolkit.renderWatDocument? (Formats.SExpEncoding.doc [x])) ==
  some "(export \"run\" (func 1))"
#guard (exportSyntax? memExport).bind
    (fun x => Binaryen.Toolkit.renderWatDocument? (Formats.SExpEncoding.doc [x])) ==
  some "(export \"memory\" (memory 0))"
#guard (exportSyntax? counterExport).bind
    (fun x => Binaryen.Toolkit.renderWatDocument? (Formats.SExpEncoding.doc [x])) ==
  some "(export \"counter\" (global 2))"
#guard (exportSyntax? runExport).bind parseExport? == some runExport
#guard (exportSyntax? memExport).bind parseExport? == some memExport
#guard (exportSyntax? counterExport).bind parseExport? == some counterExport
#guard (([runExport, memExport, counterExport].mapM exportSyntax?).bind parseFields?).map
    (·.exports) == some [runExport, memExport, counterExport]
#guard (exportSyntax? tableExport).isSome && ((exportSyntax? tableExport).bind parseExport?).isNone

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.ExportFieldExample
