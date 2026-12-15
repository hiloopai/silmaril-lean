module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Invoke.Defs

/-! # Access to the engine memory in the provider's final store -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Invoke

open Core

theorem returned_mem {H : Type} {s t : Store H} {f : Frame} {ma : Nat} {mi : MemInst}
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hp : Words.Preserves f.module s t) :
    t.mem? f ⟨0⟩ = some (ma, mi) := by
  cases h : f.module.mems[(⟨0⟩ : MemIdx).toNat]? with
  | none => simp [Store.mem?, h] at hm
  | some k => simpa [Store.mem?, h, hp.mems k (List.mem_of_getElem? h)] using hm

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Invoke
