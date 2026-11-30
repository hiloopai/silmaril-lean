module

public import Silmaril.Logic.Halting.Institution.Defs
public import Silmaril.Wasm.Binaryen.Behaviour
public import Silmaril.Wasm.Component.SyncITree.Defs

/-!
# Halting at WebAssembly exports

Core calls start from a successfully instantiated module, resolve a named export, and
check its arguments. Returns, traps and uncaught exceptions are finite results.
Component calls use the existing closed, ready, direct-canonical-lift semantics.
A return or trap completes a component call. Both adapters ask for existence of a
finite run in their chosen semantics. A nonhalting sentence is the negation of that
existence.

An arbitrary component binary, open component or component outside the ready profile
requires its own execution semantics and a correspondence argument.
-/

@[expose] public section

namespace Silmaril.Wasm.Halting

open Silmaril.Logic.Halting
open Execution.Core Numerics
open Component.SyncITree (Finishes Question)

variable {H : Type}

/-- A validated invocation of a named export after successful Core instantiation. -/
structure CoreCall (P : Profile) (host : HostSemantics H) where
  source : Module
  initialStore : Store H
  imports : List ExternAddr
  store : Store H
  instance_ : ModuleInst
  ready : Binaryen.Ready P host initialStore source imports store instance_
  exportName : String
  address : Nat
  resolves : Binaryen.exportFunc? instance_ exportName = some address
  args : List Val
  typed : InvokeOk store address args

/-- The finite-result branch of Core execution, at a fixed profile and host. -/
def coreComputation (P : Profile) (host : HostSemantics H) :
    Computation.{0, 0} (CoreCall P host) where
  Witness _ := Config H × Result
  accepts q final := Steps P host (invoke q.store q.address q.args) final.1 ∧
    final.1.code = final.2.toAdmin

/-- The Core halting model for the chosen profile and host. -/
def coreFamily (P : Profile) (host : HostSemantics H) : ModelFamily.{0} :=
  ModelFamily.single (coreComputation P host)

/-- One typed export question starting at the ready instance's store. -/
structure ComponentCall where
  source : Component.Reference.Simple
  ready : Component.SyncITree.Ready source
  question : Question source

/-- The terminal Core/ABI judgment, at a fixed grow oracle. -/
def componentComputation (oracle : SingleThreaded.GrowOracle) : Computation.{0, 0} ComponentCall where
  Witness q := q.question.Answer × Store Nat
  accepts q final := Finishes oracle q.ready q.question q.ready.inst.store final.1 final.2

/-- The direct-lift component halting model for the chosen grow oracle. -/
def componentFamily (oracle : SingleThreaded.GrowOracle) : ModelFamily.{0} :=
  ModelFamily.single (componentComputation oracle)

end Silmaril.Wasm.Halting
