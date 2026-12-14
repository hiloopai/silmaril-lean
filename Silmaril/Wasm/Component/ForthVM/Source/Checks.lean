module

meta import Silmaril.Wasm.Component.ForthVM.Linked.Run
meta import Silmaril.Wasm.Execution.ForthSource.Defs

/-! # Interpret the same compiled text in the two component binaries -/

namespace Silmaril.Wasm.ForthVMComponent.Source.Checks
open Execution

private meta def both (text : String) (input : BitVec 32) (expected : Int) : Bool :=
  match ForthSource.compile text with
  | .error _ => false
  | .ok p =>
    match Linked.run ForthLinked.Example.double.bytes p.code input with
    | some (.resolved (some [.int .s64 n])) => n == expected && run p.code input == some expected
    | _ => false

#guard both ": sq dup * ; sq" 7 49
#guard both "1 -" 0 4294967295
#guard (ForthSource.compile "+") matches .error (.underflow .add)

end Silmaril.Wasm.ForthVMComponent.Source.Checks
