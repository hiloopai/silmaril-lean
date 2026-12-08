module

public import Silmaril.Formats.JsonPointer.Defs
public meta import Lean.Meta.Tactic.Simp.RegisterCommand

/-!
# Extensible simplification attribute for `Silmaril.Formats.JsonPointer`

Registers `@[json_pointer_eval]`, an opt-in simp set used by the kernel-checked
`json_pointer_eval` tactic (`Silmaril.Formats.JsonPointer.Tactic`). Downstream
modules, custom `JsonPointerView` instances, and cached parse/evaluation theorems
may register rewrite equations with `@[json_pointer_eval]` or
`attribute [json_pointer_eval]`.
-/

public meta section

/-- Opt-in simplification rules for kernel-checked JSON Pointer evaluation
(`json_pointer_eval`). -/
register_simp_attr json_pointer_eval

end
