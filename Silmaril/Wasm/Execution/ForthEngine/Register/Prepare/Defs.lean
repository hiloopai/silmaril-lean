module

public import Silmaril.Wasm.Execution.ForthEngine.Register.Defs

/-! # The module fields relevant to instantiation of a registered dictionary -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Register

/-- Only function imports. The only startup instruction is the drop of
the declarative segment. Memory, bodies and exports are unrestricted. -/
structure Shape (m : Wasm.Module) (n : Nat) : Prop where
  count : m.imports.length = n
  providers : ∀ im ∈ m.imports, ∃ ty, im.type = .func ty
  tables : m.tables = [table n]
  elems : m.elems = [declarations n]
  globals : m.globals = []
  data : m.data = []
  start : m.start = none

end Silmaril.Wasm.Execution.ForthEngine.Register
