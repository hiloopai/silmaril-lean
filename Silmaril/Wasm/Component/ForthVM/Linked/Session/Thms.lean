module

public import Silmaril.Wasm.Component.ForthVM.Linked.Thms
public import Silmaril.Wasm.Component.Reference.DirectLift.Session.Thms
import Silmaril.Proofs.Wasm.Component.ForthVM.Linked.Session

/-! # Returning from an interpreter error on the same instance -/

public section
namespace Silmaril.Wasm.ForthVMComponent.Linked
open Component Component.Reference Component.Reference.DirectLift Runtime
open Execution Execution.Core SingleThreaded

/-- Dropping the input before a dictionary call returns an underflow code.
Calling the same component again with two increments returns twelve. -/
theorem recover (P : Numerics.Profile) (prof : ProfileKind) :
    ∃ cfg owner exports final,
      Instantiates prof (refHost P).hr (refHost P).dispatch (initConfig ()) component
        [("dict", .coreModule ForthLinked.Example.inc.module)] cfg owner exports ∧
      Session.Run (Session.namedCall P prof exports) cfg 0
        [("eval", [.int .u32 0x72, .int .u32 10]), ("eval", [.int .u32 0x77, .int .u32 10])] final
        [.resolved (some [.int .s64 (-2)]), .resolved (some [.int .s64 12])] ∧
      Session.storeOf final = (dictionary .inc).state Nat :=
  Proofs.recover P prof

end Silmaril.Wasm.ForthVMComponent.Linked
