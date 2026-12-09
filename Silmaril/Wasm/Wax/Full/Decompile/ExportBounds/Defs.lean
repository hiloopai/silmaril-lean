module

public import Silmaril.Wasm.Wax.Full.Decompile.ExportOrder.Defs

@[expose] public section

/-! # Export targets of a field kind

`ExportOrder.fieldTargets m` lists only function, global and memory targets: production
`Convert.decompile` writes an export as an attribute of the imported or defined function or
global, or the defined memory, it targets. Table and tag exports have no such field, nor do
imported memories (`Convert.decompile` rejects memory re-exports). `FieldKindExports m` says every
export of `m` is a function, global or memory export; it is a condition on export **kinds**
only, not on index ranges or counts. `nmi m` counts memory imports. The memory targets of
`fieldTargets` are `0, …, m.memories.length - 1`, without the `nmi m` offset, so they are the
indices of the defined memories when `nmi m = 0`. Otherwise a memory target need not be an
actual defined memory: an imported memory's index can coincide with one. -/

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
