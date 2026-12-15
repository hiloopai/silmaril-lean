module

public import Silmaril.Wasm.Component.Engine.Core3.Defs
public import Silmaril.Wasm.Component.Reference.Instantiate.Runtime.Defs

/-! # Start-free preparation of a root with direct canonical lifts -/

@[expose] public section

namespace Silmaril.Wasm.Component.Reference.DirectLift.Root

open Engine Instantiate Component.Runtime

/-- Only the static and preparation fields are used. Core execution and
memory growth during a call can use any profile. -/
abbrev engine := core3 SingleThreaded.neverFail

abbrev Args := List (String × ItemVal engine)

/-- The local definition frame, named function exports, and the shared
stores after zero or more start-free definitions. -/
structure State where
  frame : Frame engine := .empty
  exports : List (String × FuncId) := []
  shared : Execution.Core.Store (CanonHost engine) := {}
  funcs : List (CFuncInst engine) := []

/-- Prepare one definition. Only a lift allocates a new component function.
Exporting a function pushes its existing id back into the frame. -/
def step? (args : Args) (s : State) : Syntax.Definition Wasm.Module → Option State
  | .coreModule m =>
    some { s with frame.coreModules := s.frame.coreModules.append [m] }
  | .coreType ty =>
    some { s with frame.coreTypes := s.frame.coreTypes ++ coreTypeSlots s.frame.coreTypes ty }
  | .import_ n (.coreModule _) => do
    let .coreModule m ← args.lookup n.name | none
    some { s with frame.coreModules := s.frame.coreModules ++ [m] }
  | .coreInstance (.instantiate i wires) => do
    let m ← s.frame.coreModule? i
    let imports ← coreImportsFor? (E := engine) s.shared m wires s.frame
    let (shared, inst, none) ← engine.prepare? s.shared m imports | none
    some { s with frame.coreInstances := s.frame.coreInstances ++ [engine.exports inst], shared }
  | .alias (.coreExport i name .func) => do
    let es ← s.frame.coreInstance? i
    let v ← lookupExport? es name
    let a ← engine.asFunc? v
    some { s with frame.coreFuncs := s.frame.coreFuncs ++ [a] }
  | .type (.func ft) => do
    let ty ← resolveFuncType? s.frame ft
    some { s with frame.types := s.frame.types ++ [.func ty] }
  | .canon (.lift cf [] ft) => do
    let a ← s.frame.coreFuncs[cf]?
    let .func ty ← s.frame.types[ft]? | none
    some { s with
      frame.funcs := s.frame.funcs ++ [⟨s.funcs.length⟩]
      funcs := s.funcs ++ [.lifted a ty {} ⟨0⟩] }
  | .export_ n ⟨.func, i⟩ none => do
    let f ← s.frame.funcs[i]?
    some { s with frame.funcs := s.frame.funcs ++ [f], exports := s.exports ++ [(n.name, f)] }
  | _ => none

/-- A fuel-free sufficient check of runtime instantiation. The component
validator and root module type matcher are separate checks. Here the Core
engine checks each actual import's type when instantiating a Core module. -/
def prepare? (c : Syntax.Component Wasm.Module) (args : Args) : Option State :=
  c.foldlM (step? args) {}

end Silmaril.Wasm.Component.Reference.DirectLift.Root
