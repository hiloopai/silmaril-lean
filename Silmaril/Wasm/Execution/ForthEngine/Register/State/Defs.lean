module

public import Silmaril.Wasm.Execution.ForthEngine.Register.Defs
public import Silmaril.Wasm.Execution.Core.Step

/-! # The private registration table in a current Core store -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Register

open Silmaril.Wasm.Execution.Core

variable {H : Type}

/-- This address belongs to the module, and can differ from zero. -/
def address (mi : ModuleInst) : Nat := mi.tables.headD 0

def contents (mi : ModuleInst) (n : Nat) (ready : Bool) : TableInst :=
  ⟨⟨.i32, (table n).type.limits, .ref true (.abs .func)⟩,
    if ready then (mi.funcs.take n).map Ref.func else List.replicate n .null⟩

/-- Describes a fresh or registered private table, independently of
the provider bodies, the size of engine memory and any other tables. -/
structure Rep (s : Store H) (mi : ModuleInst) (n : Nat) (ready : Bool) : Prop where
  fits : n < 2 ^ 32
  imports : n ≤ mi.funcs.length
  localTable : mi.tables[0]? = some (address mi)
  lookup : s.tables[address mi]? = some (contents mi n ready)

/-- The entire post-store of initialization. Only one table changes. -/
def installed (s : Store H) (mi : ModuleInst) (n : Nat) : Store H :=
  s.setTable (address mi) (contents mi n true)

end Silmaril.Wasm.Execution.ForthEngine.Register
