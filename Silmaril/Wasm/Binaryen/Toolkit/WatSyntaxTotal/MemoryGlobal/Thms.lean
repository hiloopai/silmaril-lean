module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.MemoryGlobal.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.GlobalField.Thms
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Thms
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.MemoryGlobal.Readback

/-! # Read-back of types, imports, `i32` memories and defined `i32` globals

* **memory field** (`i32Memory_inverse`, `parseFields_cons_memory`, `memories_inverse_append`):
  `MemoryInverse` for every `i32` memory, from #8379's `memory_inverse` and
  `parseMemory_head`; one `parseFields?` step on a `memory` field; and a generic memories-list
  step over any already-parsed tail;
* **composition** in `moduleSyntax?` field order (types, imports, memories, globals): dispatch
  (`typeImportsMemoriesGlobalsModule_syntax_readback`) and the executable text round trip
  (`numericTypeImportsMemoriesGlobals_text_roundtrip`,
  `numericTypeImportsMemoriesGlobals_canonicalReadback`).

These are read-back statements on this subprofile only, not general Wasm validation; in
particular, several memories are admitted.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding.Wat

/-- **Standalone production inverse** of an `i32` memory field, with its dispatch head. -/
theorem i32Memory_inverse {mt : MemoryType} (ha : mt.address = .i32) : MemoryInverse mt :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.i32Memory_inverse ha

/-- One `parseFields?` dispatcher step on a `memory` field. -/
theorem parseFields_cons_memory {y : Text.SExp} {ys : List Text.SExp} {mt : MemoryType}
    {m : Wasm.Module}
    (hy : ∃ zs, Formats.SExpEncoding.toList? y = some (.atom (.sym "memory") :: zs))
    (hmt : Wat.parseMemory? y = some mt) (hm : Wat.parseFields? ys = some m) :
    Wat.parseFields? (y :: ys) = some { m with memories := mt :: m.memories } :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.parseFields?_cons_memory hy hmt hm

/-- **Generic memories-list step.** Memories whose production inverse holds are dispatched in
order over any tail `parseFields?` has already read. -/
theorem memories_inverse_append {ms : List MemoryType} (h : ∀ mt ∈ ms, MemoryInverse mt)
    {rest : List Text.SExp} {m : Wasm.Module} (hm : Wat.parseFields? rest = some m) :
    ∃ ws, ms.mapM memorySyntax? = some ws ∧
      Wat.parseFields? (ws ++ rest) = some { m with memories := ms ++ m.memories } :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.memories_inverse_append h hm

/-- **Production dispatch and syntax-tree read-back.** -/
theorem typeImportsMemoriesGlobalsModule_syntax_readback {ds : List NumericDecl}
    {ims : List Import} {ms : List MemoryType} {gs : List Global}
    (hd : ∀ d ∈ ds, NumericDeclOK d) (hi : ∀ im ∈ ims, NumericImportOK ds.length im)
    (hm : ∀ mt ∈ ms, mt.address = .i32) (hg : ∀ g ∈ gs, I32ConstGlobal g) :
    ∃ x, moduleSyntax? (typeImportsMemoriesGlobalsModule ds ims ms gs) = some x ∧
      Wat.parseSupported? x = some (typeImportsMemoriesGlobalsModule ds ims ms gs) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.typeImportsMemoriesGlobalsModule_syntax_readback
    hd hi hm hg

theorem numericTypeImportsMemoriesGlobals_parserComplete :
    CanonicalTreeParserComplete NumericTypeImportsMemoriesGlobals :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericTypeImportsMemoriesGlobals_parserComplete

/-- `NumericTypeImportsMemoriesGlobals` modules are in the renderer profile. -/
theorem numericTypeImportsMemoriesGlobals_profile {m : Wasm.Module}
    (h : NumericTypeImportsMemoriesGlobals m) : WatProfile m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericTypeImportsMemoriesGlobals_profile h

/-- **Executable round trip with every stage named.** -/
theorem numericTypeImportsMemoriesGlobals_text_roundtrip {m : Wasm.Module}
    (h : NumericTypeImportsMemoriesGlobals m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      sexpWatFullExec? .core3 text = some x ∧ Wat.parseSupported? x = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericTypeImportsMemoriesGlobals_text_roundtrip h

/-- **Executable round trip.** -/
theorem numericTypeImportsMemoriesGlobals_canonicalReadback {m : Wasm.Module}
    (h : NumericTypeImportsMemoriesGlobals m) : canonicalReadback? m = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericTypeImportsMemoriesGlobals_canonicalReadback
    h

/-- #8394's subprofile is the case with no memories. -/
theorem numericTypeImportsMemoriesGlobals_of_globals {m : Wasm.Module}
    (h : NumericTypeImportsGlobals m) : NumericTypeImportsMemoriesGlobals m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericTypeImportsMemoriesGlobals_of_globals h

/-- #8379's singleton memory module is the case with one `i32` memory and nothing else. -/
theorem numericTypeImportsMemoriesGlobals_of_memoryOnly {mt : MemoryType}
    (ha : mt.address = .i32) : NumericTypeImportsMemoriesGlobals (memoryOnlyModule mt) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericTypeImportsMemoriesGlobals_of_memoryOnly ha

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
