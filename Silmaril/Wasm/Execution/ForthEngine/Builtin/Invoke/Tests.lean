module

import Silmaril.Wasm.Execution.ForthEngine.Builtin.Invoke.Providers
import Silmaril.Wasm.Execution.ForthEngine.Providers.Thms
import Silmaril.Wasm.SingleThreaded.Exec.InterpTyped
meta import Silmaril.Wasm.Execution.ForthEngine.Builtin.Defs
meta import Silmaril.Wasm.Execution.ForthEngine.Providers.Instance
meta import Silmaril.Wasm.Execution.ForthEngine.Register.State.Defs
meta import Silmaril.Wasm.SingleThreaded.Exec.InterpTyped

/-! The generated caller resumes in the same store after a trapping assertion. -/

namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Invoke

open Core Numerics SingleThreaded

-- No restrictions on the starting store, caller, oracle or host.
example {H : Type} (P : Profile) (host : HostSemantics H) (s : Store H)
    (sx : Signedness) (vm : ModuleInst) (w : Providers.Word) :
    Contract P host (Providers.store sx s) vm (s.funcs.length + w.index) w.signature :=
  provider_contract (Providers.installed sx s w) vm

example {H : Type} (P : Profile) (host : HostSemantics H) (s : Store H)
    (d : Config H) (r : Result) :
    let u := Providers.store .signed s
    Entry.Finishes P host (invoke u (s.funcs.length + 1) [.i32 0]) d r ↔
      d = ⟨u, {}, r.toAdmin⟩ ∧ r = .trap :=
  (provider_finishes_iff (xs := [0]) (Providers.installed .signed s .assert) rfl).trans
    (and_congr_right fun _ => ⟨fun h => Option.some.inj h.symm, fun h => h ▸ rfl⟩)

private def probe (registered : Bool) (sx : Signedness) : Option Cell := do
  let m := { Providers.modInst 0 with mems := [0], tables := [0] }
  let f := Frame.forCall m [] locals
  let zero := ByteArray.mk (Array.replicate 65536 0)
  let seed ← Execution.Memory.store zero (Loc.hdr .sp).address (count := 4) 1
  let mut s : Store Nat := { Providers.store sx {} with
    mems := [⟨⟨.i32, ⟨1, some 1⟩⟩, seed⟩], tables := [Register.contents m 4 true] }
  let mut observed := 0
  -- Start with a single zero. A trap must leave this slot and both headers
  -- untouched. Push a nonzero cell and consume it with the same assertion.
  let script : List (Providers.Word × Result × Cell × Cell) :=
    [(.assert, .trap, 1, 0), (.limit, .values [.i32 0], 2, 1), (.assert, .values [.i32 0], 1, 2)]
  for (w, want, depth, pc) in script do
    let code := invokeWord registered w.index w.signature
    let (out, stopped) := Exec.runI neverFail 200 ⟨s, f, expression code⟩
    guard (stopped && out.outcome? == some want)
    s := out.store
    let mi ← s.mems[0]?
    let read := fun loc : Loc => Execution.Memory.load mi.bytes loc.address 4
    guard (read (.hdr .sp) == some depth && read (.hdr .pc) == some pc && read (.slot .data 0) == some 0)
    if w = .limit then observed ← read (.slot .data 1)
  return observed

#guard probe false .signed = some 0x7fffffff
#guard probe true .signed = some 0x7fffffff
#guard probe false .unsigned = some 0xffffffff
#guard probe true .unsigned = some 0xffffffff

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Invoke
