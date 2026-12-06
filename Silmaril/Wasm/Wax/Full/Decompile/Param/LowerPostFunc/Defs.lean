module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerPost.Defs

@[expose] public section

/-! # The post-pass on an emitted function field

`recSentinel out` is the production `rec`-sentinel check of `Lower.lowerModuleAll` (it rejects
a synthesized type that would reuse a member of a `rec` group). `NoImportIf f`: the text field
is neither an import nor a conditional; `reorderGuarded` leaves such fields unchanged.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- A text field that is neither an import nor a conditional. -/
def NoImportIf (f : Target.Text.ModuleField) : Prop := Lower.isImportField f = false ∧ isModuleIf f = false

/-- The production `rec`-sentinel check. -/
def recSentinel (out : List Target.Text.ModuleField) : Except String Unit := do
  if let some n := (out.flatMap fun f => Lower.fieldTypeRefs f ++ (Lower.fieldInstrs f).flatMap Lower.typeRefs).find?
      (·.startsWith "<rec-reuse:") then
    throw s!"not lowered yet: a function's synthesized type would reuse `{((n.drop 11).dropEnd 1).toString}`, a member of a rec group; upstream reuses it and rejects the module (module lane)"

end Silmaril.Wasm.Wax.Full.Decompile.Param
