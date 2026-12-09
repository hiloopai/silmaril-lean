module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ImportName.Defs
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ExportName.Readback

@[expose] public section

/-! # Import names: arbitrary UTF-8 import inverses

`parseImport?` decodes both names with `Unicode.utf8?`, and `nameSyntax?` succeeds on every
`String` (`name_inverse_utf8`). The existing `funcImport_inverse` and `globalImport_inverse` use
their `NameOK` premises only through `name_inverse`, to get exactly `NameInverse`. Here the import
inverses take `NameInverse` instead, which every name has. The descriptor premises are unchanged:
a function-type lookup for function imports, and `NumVal` for global imports.
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

/-- Every name has the capability. -/
theorem nameInverse_any (s : String) : NameInverse s :=
  ⟨_, (name_inverse_utf8 s).1, (name_inverse_utf8 s).2⟩

/-- A function import from the name capability and a function-type lookup. -/
theorem funcImport_inverse_of_names {I : Text.Core.IdCtx} {a b : String} {x : TypeIdx}
    (ha : NameInverse a) (hb : NameInverse b) (ht : ∃ ft, functionType? I x = some ft) :
    ImportInverse I ⟨a, b, .func x⟩ := by
  obtain ⟨ba, hsa, hpa⟩ := ha
  obtain ⟨bb, hsb, hpb⟩ := hb
  obtain ⟨ft, hft⟩ := ht
  obtain ⟨hx, hpx⟩ := index_inverse x
  refine ⟨L [K "import", .atom (.str ba), .atom (.str bb),
    L [K "func", L [K "type", K (toString x.toNat)]]], ?_, ?_, ⟨_, toList?_listOf _⟩⟩
  · simp only [importSyntax?, hft, hsa, hsb, hx]
    rfl
  · simp only [parseImport?, parseTypeUse?, toList?_listOf, hpa, hpb, hpx,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-- A global import from the name capability and a numeric value type. -/
theorem globalImport_inverse_of_names {I : Text.Core.IdCtx} {a b : String} {g : GlobalType}
    (ha : NameInverse a) (hb : NameInverse b) (hg : NumVal g.value) :
    ImportInverse I ⟨a, b, .global g⟩ := by
  obtain ⟨ba, hsa, hpa⟩ := ha
  obtain ⟨bb, hsb, hpb⟩ := hb
  obtain ⟨y, hy, hpy⟩ := globalType_inverse hg
  refine ⟨L [K "import", .atom (.str ba), .atom (.str bb), L [K "global", y]], ?_, ?_,
    ⟨_, toList?_listOf _⟩⟩
  · simp only [importSyntax?, hsa, hsb, hy]
    rfl
  · simp only [parseImport?, toList?_listOf, hpa, hpb, hpy, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def]

/-- **A function import with any names.** -/
theorem funcImport_inverse_utf8 {I : Text.Core.IdCtx} (a b : String) {x : TypeIdx}
    (ht : ∃ ft, functionType? I x = some ft) : ImportInverse I ⟨a, b, .func x⟩ :=
  funcImport_inverse_of_names (nameInverse_any a) (nameInverse_any b) ht

/-- **A global import with any names.** -/
theorem globalImport_inverse_utf8 {I : Text.Core.IdCtx} (a b : String) {g : GlobalType}
    (hg : NumVal g.value) : ImportInverse I ⟨a, b, .global g⟩ :=
  globalImport_inverse_of_names (nameInverse_any a) (nameInverse_any b) hg

/-- **A numeric import of any module**, from its kind alone: when the module's first `n` type
indices are function types, `NumericImportKindOK n` suffices, for any names. -/
theorem numericImportKind_inverse {m : Wasm.Module} {n : Nat}
    (hft : ∀ x : TypeIdx, x.toNat < n → FuncTypeAt m x) {im : Import}
    (hk : NumericImportKindOK n im.type) : ImportInverse (moduleContextAll m) im := by
  obtain ⟨a, b, ty⟩ := im
  cases ty with
  | func x => exact funcImport_inverse_utf8 a b (ctxFor_moduleContextAll m x (hft x hk))
  | global g => exact globalImport_inverse_utf8 a b hk
  | tag _ => exact hk.elim
  | memory _ => exact hk.elim
  | table _ => exact hk.elim

/-- The import block of a dispatch, from import kinds alone. -/
theorem numericImports_inverse_append {m : Wasm.Module} {n : Nat}
    (hft : ∀ x : TypeIdx, x.toNat < n → FuncTypeAt m x) {ims : List Import}
    (hk : ∀ im ∈ ims, NumericImportKindOK n im.type) {rest : List Text.SExp} {m₀ : Wasm.Module}
    (hm : parseFields? rest = some m₀) :
    ∃ ys, ims.mapM (importSyntax? (moduleContextAll m)) = some ys ∧
      parseFields? (ys ++ rest) = some { m₀ with imports := ims ++ m₀.imports } :=
  imports_inverse_append (fun im hmem => numericImportKind_inverse hft (hk im hmem)) hm

/-- Printable numeric imports are byte-bounded numeric imports. -/
theorem numericImportOK_bytes {n : Nat} {im : Import} (h : NumericImportOK n im) :
    NumericImportBytesOK n im :=
  ⟨h.1.2, h.2.1.2, h.2.2⟩

/-- The byte-profile import condition from byte-bounded numeric imports. -/
theorem importBytesOK_of_numericBytes {m : Wasm.Module} {n : Nat}
    (hft : ∀ x : TypeIdx, x.toNat < n → FuncTypeAt m x) {im : Import}
    (h : NumericImportBytesOK n im) : ImportBytesOK m im := by
  obtain ⟨a, b, ty⟩ := im
  obtain ⟨hn, hf, hk⟩ := h
  refine ⟨hn, hf, ?_⟩
  cases ty with
  | func x => exact hft x hk
  | global _ => trivial
  | tag _ => exact hk.elim
  | memory _ => exact hk.elim
  | table _ => exact hk.elim

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
