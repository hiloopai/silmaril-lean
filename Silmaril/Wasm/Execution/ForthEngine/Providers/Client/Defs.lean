module

public import Silmaril.Wasm.Execution.ForthEngine.Machine.Spec
public import Silmaril.Wasm.Execution.ForthEngine.Providers.Defs

/-! # Arithmetic words in the resident Forth list machine -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Providers.Client

def ofValue? : Core.Val → Option Cell
  | .num ⟨.int .i32, b⟩ => some b
  | _ => none

/-- Decode the all-i32 ABI in Wasm declaration order. -/
def ofResult? : Core.Result → Option (Machine.Reply Nat)
  | .values vs => (vs.mapM ofValue?).map .values
  | .trap => some .trap
  | .throw a => some (.thrown a)

/-- Use the arithmetic specification. This operation does not inspect
the Wasm module, run instructions, or read engine memory. -/
def reply? (sx : Signedness) (w : Word) (xs : List Cell) : Option (Machine.Reply Nat) :=
  (w.spec? sx xs).bind ofResult?

/-- The client supplies a dictionary index and an argument list.
Unknown indices and wrong arities are rejected before execution. -/
def run? (sx : Signedness) (id : Cell) (xs : List Cell) : Option (Machine.Reply Nat) :=
  words[id.toNat]?.bind fun w => reply? sx w xs

/-- The two arithmetic dictionaries have no observable provider state. -/
def provider (sx : Signedness) : Machine.Provider Unit Nat :=
  fun before id xs after r => after = before ∧ run? sx id xs = some r

end Silmaril.Wasm.Execution.ForthEngine.Providers.Client
