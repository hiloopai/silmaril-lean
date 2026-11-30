module

public import Silmaril.Wasm.Game.HandleAccept.Wit.Stored.OwnedMemory.Claims.Core.Scheduled.Defs
public import Silmaril.Wasm.Component.Reference.Machine.CoreGrowth.Defs
import Silmaril.Wasm.Component.Reference.Machine.CoreGrowth.Thms

public section

namespace Silmaril.Proofs.Wasm.Game.HandleAccept.Wit.OwnedMemory.Claims.PublicEmitterGrowth

open Silmaril.Wasm Silmaril.Wasm.Component Silmaril.Wasm.Component.ABI Silmaril.Wasm.Component.Canon
  Silmaril.Wasm.Component.Engine Silmaril.Wasm.Component.Runtime Silmaril.Wasm.Component.Machine
  Silmaril.Wasm.Execution.Core
open Silmaril.Wasm.Game.HandleAccept.Wit
open Stored (Signature TypeOf)
open Stored.Endpoints
open Stored.OwnedMemory.Claims (commitOwner)
open Stored.OwnedMemory.Claims.Core.Scheduled

variable {grow : SingleThreaded.GrowOracle} {sig : Signature}

theorem give_payload (inst : InstId) (destination : RecordDestination) (args : List FlatValue) :
    CoreGrowing (grow := grow) (givePayload (grow := grow) (sig := sig) inst destination args) :=
  CoreGrowing.of_program _

theorem give_flat (inst : InstId) (destination : RecordDestination) (payload : TypeOf) (args : List FlatValue) :
    CoreGrowing (grow := grow) (giveFlat (grow := grow) (sig := sig) inst destination payload args) :=
  CoreGrowing.of_program _

theorem dispatch_give (bindings : List (Binding sig)) (name : String) (type : V1.FuncType) (args : List FlatValue)
    (inst : InstId) (destination : RecordDestination) (schema : Option TypeOf)
    (_linked : resolveBinding bindings name type = .ok ⟨name, inst,
      schema.elim (.givePayload destination) (.giveFlat destination)⟩) :
    CoreGrowing (grow := grow) ((host (grow := grow) bindings).embedder name type args) :=
  CoreGrowing.of_program _

end Silmaril.Proofs.Wasm.Game.HandleAccept.Wit.OwnedMemory.Claims.PublicEmitterGrowth
