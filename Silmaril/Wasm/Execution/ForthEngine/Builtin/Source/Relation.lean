module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Source.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Machine.Image.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Memory.Defs

/-! # Resources available to the next command, including after a trap -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Source

open Core

/-- Functions may be allocated by the provider. Engine tables are unchanged.
Memory zero may grow, but its address and maximum are stable. -/
structure Post {H : Type} (b : Bounds) (ws : Words.Table) (registered ready : Bool)
    (s : Store H) (f : Frame) (ma : Nat) (mi : MemInst) (t : Store H) (g : Frame)
    (q' : Machine.State) (pages : Nat) : Prop where
  funcs : s.funcs <+: t.funcs
  tables : ∀ a ∈ f.module.tables, t.tables[a]? = s.tables[a]?
  module_eq : g.module = f.module
  locals : g.locals.length = f.locals.length
  linked : Linked t f.module ws registered ready
  fits : Machine.Fits b q'
  memory : ∃ mi' im', t.mem? g ⟨0⟩ = some (ma, mi') ∧
    mi'.type.limits.max = mi.type.limits.max ∧ mi'.pages = pages ∧
    Memory.Rep mi' im' ∧ Step.Live im' pages ∧ Machine.Rep im' q'

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Source
