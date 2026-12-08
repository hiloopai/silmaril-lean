module

public import Silmaril.Wasm.Wax.Full.Decompile.ExportOrder.Defs

@[expose] public section

/-! # Export targets of a field kind

`ExportOrder.fieldTargets m` lists only function and global targets: production
`Convert.decompile` writes an export as an attribute of the imported or defined function or
global it targets. Table, memory and tag exports have no such field. `FieldKindExports m` says
every export of `m` is a function or global export; it is a condition on export **kinds**
only, not on index ranges or counts. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.ExportBounds

open Silmaril.Wasm

/-- Function and global targets. -/
def isFieldKind : ExternIdx → Bool
  | .func _ => true
  | .global _ => true
  | _ => false

/-- Every export of `m` targets a function or a global. -/
def FieldKindExports (m : Wasm.Module) : Prop := ∀ e ∈ m.exports, isFieldKind e.index = true

instance (m : Wasm.Module) : Decidable (FieldKindExports m) :=
  inferInstanceAs (Decidable (∀ e ∈ m.exports, _))

end Silmaril.Wasm.Wax.Full.Decompile.ExportBounds
