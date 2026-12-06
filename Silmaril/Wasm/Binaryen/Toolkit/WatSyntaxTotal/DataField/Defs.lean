module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.MemoryGlobal.Defs

@[expose] public section

/-! # Data segments: inverse, printable bytes and the data subprofile

* `DataInverse d`: `dataSyntax?` succeeds on `d`, `parseData?` reads its tree back, and the tree
  has the `data` head that `parseFields?` dispatches on. This is an **S-expression** statement:
  the payload is a string atom holding the raw bytes, so it places no condition on them.
* `I32ConstData d`: `d` is passive, or active with exactly one `i32.const` offset instruction.
  The memory index is not checked against the module (scope is not validation).
* `PrintableData d`: the bytes are printable literal bytes (`LiteralBytes`, which includes the
  `u32` length bound). Only the **text** read-back needs this. It is the data part of
  `WatProfile`, whose lexical read-back (`renderModule_exec_total`) is proved only for printable
  literal bytes. The executable renderer escapes other bytes, but no theorem here covers that.
* `typeImportsMemoriesGlobalsDataModule ds ims ms gs dss` extends
  `typeImportsMemoriesGlobalsModule ds ims ms gs` with the data segments `dss`, in order.

These are read-back conditions, not Wasm validation.
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm

/-- The production inverse of one data field, at the S-expression level. -/
def DataInverse (d : Data) : Prop :=
  ∃ y, dataSyntax? d = some y ∧ parseData? y = some d ∧
    ∃ ys, Formats.SExpEncoding.toList? y = some (.atom (.sym "data") :: ys)

/-- Passive, or active with one `i32.const` offset. No condition on the bytes. -/
def I32ConstData (d : Data) : Prop :=
  d.mode = .passive ∨ ∃ mem b, d.mode = .active mem [.intConst .i32 b]

/-- The bytes are printable literal bytes: the premise of the text read-back only. -/
def PrintableData (d : Data) : Prop :=
  LiteralBytes d.bytes.data.toList

instance (d : Data) : Decidable (PrintableData d) :=
  inferInstanceAs (Decidable (LiteralBytes d.bytes.data.toList))

/-- Types `ds`, imports `ims`, memories `ms`, defined globals `gs`, then data segments `dss`. -/
def typeImportsMemoriesGlobalsDataModule (ds : List NumericDecl) (ims : List Import)
    (ms : List MemoryType) (gs : List Global) (dss : List Data) : Wasm.Module :=
  { typeImportsMemoriesGlobalsModule ds ims ms gs with data := dss }

/-- `NumericTypeImportsMemoriesGlobals` with `I32ConstData` segments after the globals. -/
def NumericTypeImportsMemoriesGlobalsData (m : Wasm.Module) : Prop :=
  ∃ ds ims ms gs dss, (∀ d ∈ ds, NumericDeclOK d) ∧
    (∀ im ∈ ims, NumericImportOK ds.length im) ∧
    (∀ mt ∈ ms, mt.address = .i32) ∧ (∀ g ∈ gs, I32ConstGlobal g) ∧
    (∀ d ∈ dss, I32ConstData d) ∧ m = typeImportsMemoriesGlobalsDataModule ds ims ms gs dss

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
