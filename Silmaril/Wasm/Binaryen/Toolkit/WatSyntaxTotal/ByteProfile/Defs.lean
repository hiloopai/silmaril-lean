module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatRenderBytes.Defs

@[expose] public section

/-! # The byte profile: `WatProfile` without the printable-byte restriction

`WatProfile` asks every string the canonical builder emits to consist of printable literal bytes
(`LiteralBytes`), because its text read-back goes through the renderer's first, escape-free route.
With the byte route (`renderWatDocument?_complete_bytes`), only the `u32` length bound remains.
The builder emits strings in exactly two places, and they are different kinds of data:

* **Raw data bytes** (`DataBytesOK`): a data segment's payload is a `ByteArray`. Any bytes are
  allowed, including bytes that are not printable and byte strings that are not valid UTF-8.
  Only `U32Len` of the payload is required.
* **UTF-8 names** (`NameBytesOK`): import module and field names and export names are Lean
  `String`s, so they are sequences of Unicode scalar values by type, and the builder emits their
  UTF-8 encoding `s.toUTF8`. That encoding is always valid UTF-8; non-ASCII, control, `"` and
  `\` characters are allowed and are written as escapes. Only `U32Len` of the encoding is
  required.

`WatProfileBytes` is `WatProfile` with `DataOK`, `NameOK` and `ImportOK` replaced by these.
Every other conjunct is unchanged. `WatSyntaxTotal/Defs` itself is not modified.
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm

/-- A Wasm name whose UTF-8 byte length is below the `u32` bound. Names are `String`s, so the
encoding is valid UTF-8 by construction. -/
def NameBytesOK (s : String) : Prop := U32Len s.toUTF8.data.toList

/-- A data segment: its raw payload fits the `u32` length bound (any bytes), and an active
segment's offset is a constant expression. -/
def DataBytesOK (d : Data) : Prop :=
  U32Len d.bytes.data.toList ∧
    match d.mode with
    | .active _ e => ConstOK e
    | .passive => True

/-- `ImportOK` with `NameBytesOK` names. -/
def ImportBytesOK (m : Wasm.Module) (im : Import) : Prop :=
  NameBytesOK im.moduleName ∧ NameBytesOK im.name ∧
    match im.type with
    | .func x => FuncTypeAt m x
    | .tag x => FuncTypeAt m x
    | _ => True

/-- **The byte profile.** `WatProfile` with length-only names and data payloads. -/
def WatProfileBytes (m : Wasm.Module) : Prop :=
  (∀ rt ∈ m.types, RecTypeOK rt) ∧ (∀ im ∈ m.imports, ImportBytesOK m im) ∧
    (∀ t ∈ m.tags, FuncTypeAt m t) ∧ (∀ g ∈ m.globals, GlobalOK g) ∧
    (∀ t ∈ m.tables, TableOK t) ∧ (∀ f ∈ m.funcs, FuncOK m f) ∧
    (∀ d ∈ m.data, DataBytesOK d) ∧ (∀ e ∈ m.elems, ElemOK e) ∧
    (∀ e ∈ m.exports, NameBytesOK e.name)

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
