module

import Silmaril.Wasm.Execution.ForthEngine.Providers.Thms
import Silmaril.Data.IncludeBytes

/-! File identity, the two integer interpretations and reuse after a trap. -/

namespace Silmaril.Wasm.Execution.ForthEngine.Providers

open Core Numerics

example : bytes .signed = include_bytes "../../../../../examples/wasm-demos/forth-engine-providers/signed.wasm" :=
  by decide +kernel
example : bytes .unsigned = include_bytes "../../../../../examples/wasm-demos/forth-engine-providers/unsigned.wasm" :=
  by decide +kernel

example : Word.divmod.spec? .signed [13] = none := rfl
example : Word.assert.spec? .unsigned [0] = some .trap := rfl
example : Word.limit.spec? .unsigned [] = some (.values [.i32 (-1)]) := by decide +kernel
example : Word.divmod.spec? .signed [0x80000000, -1] = some .trap := by decide +kernel
example : Word.divmod.spec? .unsigned [0x80000000, -1] = some (.values [.i32 0x80000000, .i32 0]) :=
  by decide +kernel
example : Word.divmod.spec? .unsigned [-13, 5] = some (.values [.i32 3, .i32 858993456]) :=
  by decide +kernel

-- Both modules can coexist. The caller selects a provider by its import addresses.
private def both : Store Nat := store .unsigned (store .signed {})

example : Words.resolveAll? both (dictionary 4) table = some [4, 5, 6, 7] :=
  resolveAll (installed .unsigned (store .signed {}))

private theorem signed_here : Installed .signed both 0 :=
  installed_of_prefix (installed .signed ({} : Store Nat)) (List.prefix_append ..)

variable (P : Profile) (host : HostSemantics Nat)

-- A failed invocation yields exactly the store used by the next invocation.
example : Steps P host (invoke both 2 [.i32 3, .i32 0]) ⟨both, {}, [.trap]⟩ ∧
    Steps P host (invoke both 2 [.i32 (-13), .i32 5]) ⟨both, {}, vals [.i32 (-3), .i32 (-2)]⟩ :=
  ⟨invoke_steps (signed_here .divmod) (xs := [3, 0]) (r := .trap) rfl,
    invoke_steps (signed_here .divmod) (xs := [-13, 5]) (r := .values [.i32 (-3), .i32 (-2)])
      (by decide +kernel)⟩

end Silmaril.Wasm.Execution.ForthEngine.Providers
