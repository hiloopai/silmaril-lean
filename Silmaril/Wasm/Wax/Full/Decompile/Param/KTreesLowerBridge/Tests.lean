module

import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerBridge.Thms

/-! # Production compile-back with well-typed direct calls at arbitrary depth

The nested self-calls exceed both former dispatch bounds at 100000 levels.
The pipeline equation follows symbolically for every length of the chain. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerBridgeTests

open Silmaril.Wasm.Wax.Full

example (fs : List (String × KFn)) (hcalls : callsOk fs = true) : KTreesElabsTo fs :=
  ktreesElabsTo_of_callsOk fs hcalls

example (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true) :
    RoundTrip.pipeline (ktreesMod fs) = .ok (ktreesMod fs) :=
  pipeline_ktreesMod_of_callsOk fs hlen hnd hcalls

def nested : Nat → KTree .i64
  | 0 => .param 0
  | n + 1 => .call 0 (nested n) (.param 1)

theorem nested_callsOk (n : Nat) : (nested n).callsOk [.i64] = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [nested, KTree.callsOk, ih]

theorem nested_depths (n : Nat) : (nested n).depth = n ∧ (nested n).elabDepth = 2 * n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih => simp [nested, KTree.depth, KTree.elabDepth, ih.1, ih.2, Nat.mul_succ]

example : Lower.dispatchFuel < (nested 100000).depth + 2 ∧ 99999 < (nested 100000).elabDepth := by
  rw [(nested_depths 100000).1, (nested_depths 100000).2]
  decide

def profile (n : Nat) : List (String × KFn) := [("self", ⟨.i64, nested n⟩)]

example (n : Nat) : RoundTrip.pipeline (ktreesMod (profile n)) = .ok (ktreesMod (profile n)) :=
  pipeline_ktreesMod_of_callsOk (profile n) (by simp [profile]) (by simp [profile])
    (by simp [profile, callsOk, nested_callsOk])

end Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerBridgeTests
