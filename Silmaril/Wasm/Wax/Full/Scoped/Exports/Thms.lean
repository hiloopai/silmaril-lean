module

public import Silmaril.Wasm.Wax.Full.Scoped.Erase.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.ExportOrder.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Attributes.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Scoped.Exports.Order

/-! The scoped fragment has only function imports and definitions. Its field order visits
each absolute index once, provided the count fits. The production attribute reader keeps
aliases in source order. These laws concern the export projection, independent of bodies. -/

public section

namespace Silmaril.Wasm.Wax.Full.Scoped

open Decompile Decompile.ExportOrder

theorem importAttribute (f name : String) (attrs : List Attribute) :
    Lower.exports f (Convert.stringAttr "import" name :: attrs) = Lower.exports f attrs := by
  simp [Lower.exports, Convert.stringAttr]

/-- Concatenate the inline exports from production attribute lowering, in field order. -/
theorem Module.fieldOrder {h} (m : Module h) (size : h.imports.length + h.defs.length ≤ 2 ^ 32) :
    ((List.range (h.imports.length + h.defs.length)).mapM (fun i =>
      (Lower.exports (Convert.funcName i) (attributes h i)).map
        (fun ns => ns.map fun n => Export.mk n (.func ⟨Convert.idx i⟩)))).map List.flatten =
      .ok (withFieldOrderExports m.compile.erase).exports :=
  Proofs.Wasm.Wax.Full.Scoped.Exports.fieldOrder m size

theorem Module.exportsCanonical {h} (m : Module h) (size : h.imports.length + h.defs.length ≤ 2 ^ 32) :
    ExportsInFieldOrder (withFieldOrderExports m.compile.erase) :=
  Proofs.Wasm.Wax.Full.Scoped.Exports.canonical m size

theorem Module.exportPerm {h} (m : Module h) (size : h.imports.length + h.defs.length ≤ 2 ^ 32) :
    (withFieldOrderExports m.compile.erase).exports.Perm m.compile.erase.exports :=
  Proofs.Wasm.Wax.Full.Scoped.Exports.perm m size

theorem Module.exportNamesDistinct {h} (m : Module h) (size : h.imports.length + h.defs.length ≤ 2 ^ 32) :
    ((withFieldOrderExports m.compile.erase).exports.map Export.name).Nodup :=
  ((m.exportPerm size).map Export.name).nodup_iff.mpr m.ready.distinct

theorem Module.exportAliases {h} (m : Module h) (size : h.imports.length + h.defs.length ≤ 2 ^ 32)
    (x : ExternIdx) :
    (withFieldOrderExports m.compile.erase).exports.filter (·.index == x) =
      m.compile.erase.exports.filter (·.index == x) :=
  Proofs.Wasm.Wax.Full.Scoped.Exports.aliases m size x

/-- Static lookup, including missing names. Does not cover order-sensitive enumeration. -/
theorem Module.exportLookup {h} (m : Module h) (size : h.imports.length + h.defs.length ≤ 2 ^ 32)
    (name : String) :
    (withFieldOrderExports m.compile.erase).exports.find? (·.name == name) =
      m.compile.erase.exports.find? (·.name == name) :=
  Proofs.Wasm.Wax.Full.Scoped.Exports.lookup m size name

end Silmaril.Wasm.Wax.Full.Scoped
