module

public import Silmaril.Wasm.Component.ForthEngine.Engine.Providers
public import Silmaril.Wasm.Component.ForthEngine.Engine.Init
public import Silmaril.Wasm.Component.ForthEngine.Session.Thms
import Silmaril.Proofs.Wasm.Component.ForthEngine.Engine.Register

/-! # Component sessions of the emitted resident interpreter -/

public section
namespace Silmaril.Wasm.ForthEngineComponent

open Execution.ForthEngine Execution.Core SingleThreaded Component Component.Reference Numerics

variable {b : Bounds} {ws : Words.Table} {reg : Bool} {pages : Option Nat} {core bytes : ByteArray}
  {args : DirectLift.Root.Args} {P : Profile} {prof : ProfileKind} {t : Store Nat} {xs : List (Input reg)}
  {outs : List CallOutcome}

/-- Decoding the Component recovers the exact checked interpreter,
including the private memory maximum and optional registration table. -/
theorem engine_decode (he : Module.emit b ws reg pages = .ok core)
    (hw : wrap ws reg core = .ok bytes) :
    Component.Conformance.decodeRef bytes = .ok (component ws reg (Module.engine b ws reg pages)) :=
  wrap_decodes hw (Module.emit_decode he)

/-- The emitted interpreter implements the finite Core sessions on its
actual post-link store at every profile. -/
theorem engine_executes_iff (he : Module.emit b ws reg pages = .ok core)
    (hw : wrap ws reg core = .ok bytes) (d : Link ws reg (Module.engine b ws reg pages) args) :
    Executes P prof bytes args xs t outs ↔
      ∃ rs, Session.Run (coreStep P d.inst) d.store xs t rs ∧ Observations xs rs outs :=
  executes_iff hw (Module.emit_decode he) d

/-- Any positive number of calls installs the linked word addresses once
and returns zero every time. The rest of the shared store is unchanged. -/
theorem initializes_iff (he : Module.emit b ws true pages = .ok core)
    (hw : wrap ws true core = .ok bytes) (d : Link ws true (Module.engine b ws true pages) args)
    (k : Nat) :
    Executes P prof bytes args (List.replicate (k + 1) Input.register) t outs ↔
      t = Register.installed d.store d.inst ws.length ∧
      outs = List.replicate (k + 1) (statusOut 0) :=
  Proofs.initializes_iff he hw d k

end Silmaril.Wasm.ForthEngineComponent
