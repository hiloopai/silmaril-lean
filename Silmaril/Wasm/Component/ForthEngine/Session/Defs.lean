module

public import Silmaril.Wasm.Component.ForthEngine.Interface.Scalar

/-! # One Forth component, one mutable engine, many calls -/

@[expose] public section
namespace Silmaril.Wasm.ForthEngineComponent

open Component Component.Reference Component.Reference.DirectLift Component.Runtime
open Execution.Core Numerics SingleThreaded
open Silmaril.Proofs.Wasm.Component.Reference (Store.mapH)

/-- Facts about linking the Core modules. No premise about a Component
lift or a guest execution is required. The dictionary instances must have
no start functions; registration, when enabled, is an ordinary request. -/
structure Link (ws : Execution.ForthEngine.Words.Table) (registered : Bool) (m : Wasm.Module) (args : Root.Args) where
  providers : Root.State
  imports : List ExternAddr
  shared : Store (CanonHost Root.engine)
  inst : ModuleInst
  addr : Method → Nat
  supplied : Root.prepare? (dictionaries ws) args = some providers
  resolved : Instantiate.coreImportsFor? (E := Root.engine)
    providers.shared m (wires ws) providers.frame = some imports
  installed : Engine.Core3.prepareE? providers.shared m imports = some (shared, inst, none)
  exported : ∀ e ∈ Method.all registered, Game.Accept.exportFunc? inst e.name = some (addr e)
  typed : ∀ e ∈ Method.all registered, ∃ fi,
    (Store.mapH (fun _ => (0 : Nat)) shared).funcs[addr e]? = some fi ∧
      Wasm.Validation.Expand fi.type (fnOf e.export_.ty.flat).toComp

variable {ws : Execution.ForthEngine.Words.Table} {registered : Bool} {m : Wasm.Module} {args : Root.Args}

/-- The Core session starts with the linked memory, tables and functions. -/
def Link.store (d : Link ws registered m args) : Store Nat := Store.mapH (fun _ => 0) d.shared

/-- Decode the deployed bytes, instantiate once and issue named calls to
the reference machine. Observe all replies and the actual final Core store. -/
def Executes (P : Profile) (prof : ProfileKind) (bytes : ByteArray) (args : Root.Args)
    (xs : List (Input registered)) (t : Store Nat) (outs : List CallOutcome) : Prop :=
  ∃ c cfg owner exports final,
    Conformance.decodeRef bytes = .ok c ∧
    Instantiates prof (refHost P).hr (refHost P).dispatch (initConfig ()) c args cfg owner exports ∧
    Session.Run (Session.namedCall P prof exports) cfg 0 (xs.map Input.named) final outs ∧
    t = Session.storeOf final

/-- Reading the replies of a Core session at the canonical ABI. Issued
calls end at the first trap. Numeric error statuses do not end a session. -/
inductive Observations : List (Input registered) → List Execution.ForthEngine.Session.Reply →
    List CallOutcome → Prop where
  | nil : Observations [] [] []
  | ret {i xs r rs vs outs} (report : Reports i.method.export_ (.resolved (some vs)) r)
      (rest : Observations xs rs outs) :
      Observations (i :: xs) (.done r :: rs) (.resolved (some vs) :: outs)
  | trap {i r} (report : Reports i.method.export_ .trap r) : Observations [i] [.done r] [.trap]

/-- An independent Core call checks the name and arguments in the current
store. The Core session can be used with an abstract machine's `Exact`. -/
def coreStep (P : Profile) (mi : ModuleInst) :
    Execution.ForthEngine.Session.Transition (Store Nat) (Input registered)
      Execution.ForthEngine.Session.Reply :=
  fun s i => Execution.ForthEngine.Session.Call P Det.noHost mi s i.request

end Silmaril.Wasm.ForthEngineComponent
