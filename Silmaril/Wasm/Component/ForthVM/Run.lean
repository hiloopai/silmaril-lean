module

public import Silmaril.Wasm.Component.Conformance.ToRef.Defs
public import Silmaril.Wasm.Component.Reference.Defs
public import Silmaril.Wasm.Component.ForthVM.Defs

/-! # Calling the emitted component in Silmaril's executable reference engine -/

@[expose] public section
namespace Silmaril.Wasm.ForthVMComponent
open Component Component.Reference Component.Engine Component.Machine

/-- Decode, validate, instantiate, resolve the export and invoke it. Fuel
bounds the driver separately for instantiation and the call. -/
def call? (bytes : ByteArray) (code input : BitVec 32) (fuel : Nat := 20000)
    (imports : Instantiate.Exports (core3 SingleThreaded.neverFail) := []) : Option CallOutcome := do
  let c ← (Conformance.decodeRef bytes).toOption
  let _ ← (check? Features.p2 c).toOption
  let emb : Embedder (core3 SingleThreaded.neverFail) Unit :=
    { X := core3Exec SingleThreaded.neverFail, hr := fun _ _ => false, host := Canon.HostImpl.none }
  let (inst, _, exports) ← emb.instantiateRun Oracle.first fuel c imports (initConfig ())
  let f ← exports.lookup "eval"
  let result ← emb.callTop Oracle.first fuel ⟨0⟩ f [.int .u32 code.toNat, .int .u32 input.toNat] inst.config
  callOutcome? ⟨0⟩ result

/-- Negative Forth answers are ordinary returns. Failure to obtain a signed
return, including driver exhaustion, gives `none`. -/
def run (code input : BitVec 32) (fuel : Nat := 20000) : Option Int :=
  match call? bytes code input fuel with
  | some (.resolved (some [.int .s64 n])) => some n
  | _ => none

end Silmaril.Wasm.ForthVMComponent
