module

import Silmaril.Wasm.Execution.ForthEngine.Providers.Client.Thms
import Silmaril.Wasm.Execution.ForthEngine.Providers.Thms

/-! Arity, reply decoding and arithmetic in an arbitrary initial Core store. -/

namespace Silmaril.Wasm.Execution.ForthEngine.Providers.Client

open Core Numerics

example : ofResult? (.values [.i32 7, .i64 3]) = none := rfl
example : ofResult? (.throw 9) = some (.thrown 9) := rfl
example : run? .signed 4 [] = none := rfl
example : run? .signed 2 [15] = none := rfl
example : run? .unsigned 1 [0] = some .trap := rfl
example : run? .signed 1 [5] = some (.values []) := by decide +kernel

-- Declaration order places the remainder below the quotient.
example : provider .signed () 2 [-13, 5] () (.values [-3, -2]) := ⟨rfl, by decide +kernel⟩
example : provider .unsigned () 2 [-13, 5] () (.values [3, 858993456]) := ⟨rfl, by decide +kernel⟩
example : provider .signed () 3 [0x80000000, -1] () .trap := ⟨rfl, by decide +kernel⟩

-- Invocations locate the provider after all pre-existing functions.
example {H : Type} (P : Profile) (host : HostSemantics H) (initial : Store H) :
    let s := store .unsigned initial
    let r := Result.values [.i32 3, .i32 858993456]
    Entry.Finishes P host (invoke s (initial.funcs.length + 2) [.i32 (-13), .i32 5]) ⟨s, {}, r.toAdmin⟩ r :=
  (finishes_iff (vm := modInst initial.funcs.length) (id := 2) (xs := [-13, 5])
    (installed .unsigned initial) List.prefix_rfl (index_eq .divmod) rfl rfl).mpr
    ⟨rfl, .values [3, 858993456], by decide +kernel, rfl⟩

end Silmaril.Wasm.Execution.ForthEngine.Providers.Client
