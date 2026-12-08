module

public import Silmaril.Wasm.Wax.Full.Decompile.ExportOrder.Defs

@[expose] public section

/-! # Export targets of a field kind

`ExportOrder.fieldTargets m` lists only function, global and defined-memory targets: production
`Convert.decompile` writes an export as an attribute of the imported or defined function or
global, or the defined memory, it targets. Table and tag exports have no such field, and neither
has an imported memory (`Convert.decompile` rejects memory imports). `FieldKindExports m` says
every export of `m` is a function, global or memory export; it is a condition on export
**kinds** only, not on index ranges or counts. `nmi m` counts memory imports; the memory targets
of `fieldTargets` start at index 0, so they are the defined memories exactly when `nmi m = 0`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.ExportBounds

open Silmaril.Wasm

/-- Function, global and memory targets. -/
def isFieldKind : ExternIdx → Bool
  | .func _ => true
  | .global _ => true
  | .memory _ => true
  | _ => false

/-- The number of memory imports in `ims`. -/
def nmi' (ims : List Wasm.Import) : Nat :=
  (ims.filter fun im => match im.type with | .memory _ => true | _ => false).length

/-- The number of memory imports of `m`. -/
def nmi (m : Wasm.Module) : Nat := nmi' m.imports

/-- Every export of `m` targets a function, a global or a memory. -/
def FieldKindExports (m : Wasm.Module) : Prop := ∀ e ∈ m.exports, isFieldKind e.index = true

instance (m : Wasm.Module) : Decidable (FieldKindExports m) :=
  inferInstanceAs (Decidable (∀ e ∈ m.exports, _))

end Silmaril.Wasm.Wax.Full.Decompile.ExportBounds
