module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.DataField.Thms
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.DataField.Defs

/-! # Data segments: witnesses

* `printable`: one `i32` memory, a passive segment `"hi"` and an active segment at memory 0 with
  offset `i32.const 16` holding `"abc"`. The kernel-checked text round trip
  (`printable_canonicalReadback`) uses the printable-byte premise, which `decide` discharges.
* `raw`: one memory and a passive segment holding the bytes `0x00 0xff`. Its bytes are not
  printable (`raw_not_printable`), so the text theorem does not apply. The S-expression read-back
  still holds as a theorem (`raw_syntax_readback`).

The `#guard`s are executable checks, not theorems:
* they pin the rendered text of both modules;
* for `raw`, the executable `canonicalReadback?` also succeeds (the renderer escapes the bytes),
  but no theorem here covers that path.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.DataFieldExample

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

def memories : List MemoryType := [⟨.i32, ⟨1, none⟩⟩]

def segments : List Data :=
  [⟨⟨#[104, 105]⟩, .passive⟩,
   ⟨⟨#[97, 98, 99]⟩, .active ⟨⟨0, by decide⟩⟩ [.intConst .i32 16]⟩]

def printable : Wasm.Module := typeImportsMemoriesGlobalsDataModule [] [] memories [] segments

def raw : Wasm.Module :=
  typeImportsMemoriesGlobalsDataModule [] [] memories [] [⟨⟨#[0, 255]⟩, .passive⟩]

theorem printable_subprofile : NumericTypeImportsMemoriesGlobalsData printable := by
  refine ⟨[], [], memories, [], segments, by simp, by simp, ?_, by simp, ?_, rfl⟩
  · intro mt hmt
    rcases List.mem_cons.mp hmt with rfl | hmt
    · rfl
    simp at hmt
  · intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact Or.inl rfl
    rcases List.mem_cons.mp hd with rfl | hd
    · exact Or.inr ⟨_, _, rfl⟩
    simp at hd

theorem printable_bytes : ∀ d ∈ printable.data, PrintableData d := by
  intro d hd
  rcases List.mem_cons.mp hd with rfl | hd
  · decide
  rcases List.mem_cons.mp hd with rfl | hd
  · decide
  simp at hd

/-- **Kernel-checked text round trip**, under the printable-byte premise. -/
theorem printable_canonicalReadback : canonicalReadback? printable = some printable :=
  numericTypeImportsMemoriesGlobalsData_canonicalReadback printable_subprofile printable_bytes

/-- **S-expression read-back** of a segment with non-printable bytes. -/
theorem raw_syntax_readback :
    ∃ x, moduleSyntax? raw = some x ∧ parseSupported? x = some raw :=
  typeImportsMemoriesGlobalsDataModule_syntax_readback (by simp) (by simp)
    (fun mt hmt => by
      rcases List.mem_cons.mp hmt with rfl | hmt
      · rfl
      simp at hmt)
    (by simp)
    (fun d hd => by
      rcases List.mem_cons.mp hd with rfl | hd
      · exact Or.inl rfl
      simp at hd)

/-- The text theorem's premise fails for `raw`. -/
theorem raw_not_printable : ¬ ∀ d ∈ raw.data, PrintableData d := by
  intro h
  have := h _ List.mem_cons_self
  revert this
  decide

#guard (moduleSyntax? printable).bind Silmaril.Wasm.Binaryen.Toolkit.renderWatDocument? ==
  some "(module (memory 1) (data \"hi\") (data (memory 0) (offset i32.const 16) \"abc\"))"
#guard (moduleSyntax? raw).bind Silmaril.Wasm.Binaryen.Toolkit.renderWatDocument? ==
  some "(module (memory 1) (data \"\\00\\ff\"))"
#guard (canonicalReadback? raw).isSome

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.DataFieldExample
