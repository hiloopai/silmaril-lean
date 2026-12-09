module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ByteProfile.Thms
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ByteProfile.Defs

/-! # The byte profile: witnesses for raw data bytes and for a UTF-8 name

* `allBytesModule`: one `i32` memory and a passive segment holding all 256 byte values, which
  is neither printable nor valid UTF-8. `allBytes_canonicalReadback` is a kernel-checked exact
  text read-back from `numericTypeImportsMemoriesGlobalsData_canonicalReadback_bytes`, with only
  the `u32` length bound.
* `nameModule`: one memory exported under the name `"é\n\"\\"`, which has a non-ASCII
  character, a control character, a quote and a backslash. `nameModule_profileBytes` puts it in
  `WatProfileBytes` (a name `NameOK` rejects), and `nameModule_render` is the theorem-level
  render-and-lex round trip of its canonical tree. A full `canonicalReadback?` theorem would
  need an export subprofile without `NameOK`, which this change does not add. The `#guard` for
  it below is an executable check only.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.ByteProfileExample

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

def allBytes : ByteArray := ⟨((List.range 256).map UInt8.ofNat).toArray⟩

def allBytesModule : Wasm.Module :=
  typeImportsMemoriesGlobalsDataModule [] [] [⟨.i32, ⟨1, none⟩⟩] [] [⟨allBytes, .passive⟩]

theorem allBytes_subprofile : NumericTypeImportsMemoriesGlobalsData allBytesModule := by
  refine ⟨[], [], [⟨.i32, ⟨1, none⟩⟩], [], [⟨allBytes, .passive⟩], by simp, by simp, ?_, by simp,
    ?_, rfl⟩
  · intro mt hmt
    rcases List.mem_cons.mp hmt with rfl | hmt
    · rfl
    simp at hmt
  · intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact Or.inl rfl
    simp at hd

/-- **Exact text read-back of all 256 byte values**, with only the `u32` length bound. -/
theorem allBytes_canonicalReadback : canonicalReadback? allBytesModule = some allBytesModule :=
  numericTypeImportsMemoriesGlobalsData_canonicalReadback_bytes allBytes_subprofile
    (fun d hd => by
      rcases List.mem_cons.mp hd with rfl | hd
      · simp [U32Len, allBytes]
      simp at hd)

def name : String := "é\n\"\\"

def nameModule : Wasm.Module :=
  { memories := [⟨.i32, ⟨1, none⟩⟩], exports := [⟨name, .memory ⟨⟨0, by decide⟩⟩⟩] }

theorem name_not_nameOK : ¬ NameOK name := by decide

theorem nameModule_profileBytes : WatProfileBytes nameModule := by
  refine ⟨by simp [nameModule], by simp [nameModule], by simp [nameModule], by simp [nameModule],
    by simp [nameModule], by simp [nameModule], by simp [nameModule], by simp [nameModule], ?_⟩
  intro e he
  simp only [nameModule, List.mem_singleton] at he
  subst he
  show U32Len name.toUTF8.data.toList
  decide

/-- **Render and lex the canonical tree of a module with a UTF-8 name**, exactly. -/
theorem nameModule_render :
    ∃ x text, moduleSyntax? nameModule = some x ∧
      Silmaril.Wasm.Binaryen.Toolkit.renderWatDocument? x = some text ∧
      Formats.SExpEncoding.Wat.sexpWatFullExec? .core3 text = some x :=
  renderModule_exec_total_bytes nameModule_profileBytes

#guard (moduleSyntax? nameModule).bind Silmaril.Wasm.Binaryen.Toolkit.renderWatDocument? ==
  some "(module (memory 1) (export \"\\c3\\a9\\0a\\22\\5c\" (memory 0)))"
#guard (canonicalReadback? nameModule).map (·.exports.map (·.name)) == some [name]

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.ByteProfileExample
