module

public import Silmaril.Wasm.Wax.Full.Compile.Target.Atomics.Defs

public section

/-! # Atomic opcode table: properties -/

namespace Silmaril.Wasm.Wax.Full.Target.Atomics

/-- The table has 66 entries: notify, two waits, and seven variants each of load,
store and the seven read-modify-write operators. -/
theorem table_length : table.length = 66 := by decide

/-- Sub-opcodes are pairwise distinct. -/
theorem table_codes_nodup : (table.map (·.1)).Nodup := by decide

/-- Operations are pairwise distinct. -/
theorem table_ops_nodup : (table.map (·.2)).Nodup := by decide

/-- Decoding a table operation's sub-opcode gives the operation back. -/
theorem ofOpcode?_opcode? : ∀ e ∈ table, ofOpcode? e.1 = some e.2 ∧ opcode? e.2 = some e.1 := by
  decide

/-- The mnemonics of the table's operations are pairwise distinct. -/
theorem table_names_nodup : (table.map (name ·.2)).Nodup := by decide

end Silmaril.Wasm.Wax.Full.Target.Atomics
