module

import Silmaril.Wasm.Component.ForthVM.Linked.Run
meta import Silmaril.Wasm.Component.ForthVM.Linked.Run
meta import Silmaril.Wasm.Component.ForthVM.Linked.Defs
meta import Silmaril.Data.IncludeBytes

/-! # One binary, three Core providers, no host word -/

namespace Silmaril.Wasm.ForthVMComponent.Linked.Checks
open Execution.ForthLinked

private meta def yields (b : ByteArray) (c x : BitVec 32) (expected : Int) : Bool :=
  match run b c x with
  | some (.resolved (some [.int .s64 n])) => n == expected
  | _ => false

#guard yields Example.inc.bytes 0x77 10 12
#guard yields Example.double.bytes 0x77 10 40
#guard yields Example.inc.bytes 0x471 7 15
#guard yields Example.double.bytes 0x471 7 21
#guard yields Example.inc.bytes 7 0xffffffff 0
#guard yields Example.double.bytes 0x711 1 (-3)
#guard yields Example.inc.bytes 0x71 1 (-4)

private meta def counter : ByteArray :=
  include_bytes "../../../../../examples/wasm-demos/forth-linked/counter.wasm"

#guard yields counter 0x72 0 (-2)
#guard yields counter 0x77 10 13
#guard (run counter 7 0) matches some .trap
#guard (run .empty 7 1).isNone
#guard (run Execution.ForthVM.bytes 7 1).isNone
#guard (call? Linked.bytes 7 1).isNone

#guard (Dictionary.read? Example.inc.bytes).isSome
#guard (Dictionary.read? Example.double.bytes).isSome
#guard (Dictionary.read? counter).isSome
#guard (Dictionary.read? .empty).isNone
#guard (Dictionary.read? Execution.ForthVM.bytes).isNone

end Silmaril.Wasm.ForthVMComponent.Linked.Checks
