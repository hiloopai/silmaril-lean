module

public import Silmaril.Wasm.Component.ForthVM.Linked.Defs
public import Silmaril.Wasm.Component.Reference.DirectLift.Init.Thms
public import Silmaril.Wasm.Institution.DirectLiftTerminal.Thms
import Silmaril.Proofs.Wasm.Component.ForthVM.Linked.Link

/-! # A dictionary and call as a model in the direct-lift institution -/

public section
namespace Silmaril.Wasm.ForthVMComponent.Linked
open Component Component.Reference Component.Reference.DirectLift
open Institution.DirectLiftTerminal Runtime Execution Execution.Core
open Numerics (Profile)

/-- The executable certificate checker accepts precisely the decodable dictionaries. -/
theorem read_iff (bytes : ByteArray) :
    (Dictionary.read? bytes).isSome ↔ ∃ d : Dictionary, Wasm.Binary.Core.decode? bytes = some d.module :=
  Proofs.read_iff bytes

variable (d : Dictionary) (P : Profile) (prof : ProfileKind) (code input : ForthVM.Cell)

/-- The same open syntax works for every module. -/
theorem importing_eq (provider : Wasm.Module) :
    (wire provider).importing declarations = component := rfl

theorem installed : ForthLinked.Installed (d.state Nat) d.word d.entry :=
  Proofs.installed d

/-- Both preparations and the resolution of the Core import follow from
the provider certificate. -/
noncomputable def prepared :
    (wire d.module).Prepared P (d.state (CanonHost (core3P P))) d.entry :=
  Proofs.prepared d P

theorem instantiates_iff (cfg : Machine.Config (core3P P) Unit) (owner : InstId)
    (exports : List (String × FuncId)) :
    Instantiates prof (refHost P).hr (refHost P).dispatch (initConfig ()) component
      [("dict", .coreModule d.module)] cfg owner exports ↔
      cfg = (wire d.module).ready (d.state (CanonHost (core3P P))) d.entry ∧
        owner = ⟨0⟩ ∧ exports = [("eval", ⟨0⟩)] :=
  DirectWire.instantiates_import_iff declarations (prepared d P)

theorem boundary :
    Boundary d.scalar (d.state (CanonHost (core3P P))) Wrapper.evalExport
      (Wrapper.args code input) (d.question code input) :=
  Proofs.boundary d P code input

/-- The embedded and imported wires have the same ready state. Record this
state and the typed invocation in the stock direct-lift model category. -/
@[expose] noncomputable def model : ComponentModel P Wrapper.evalExport where
  wire := wire d.module
  shared := d.state (CanonHost (core3P P))
  entry := d.scalar
  question := d.question code input
  args := Wrapper.args code input
  profile := prof
  call := 0
  prepared := prepared d P
  boundary := boundary d P code input
  signature := rfl
  named := rfl

theorem reduct : (model d P prof code input).reduct =
    invoke (d.state Nat) d.entry [.i32 code, .i32 input] := by
  simp only [ComponentModel.reduct, model, Proofs.state_mapH]
  rfl

theorem example_prepared (e : ForthLinked.Example) :
    Engine.Core3.prepareE? {} e.module [] = some (e.store Empty, ForthLinked.exampleInst, none) :=
  Proofs.examplePrepared e

/-- Two closed providers are certified without a hypothesis about execution. -/
@[expose] def dictionary (e : ForthLinked.Example) : Dictionary where
  module := e.module
  store := e.store Empty
  inst := ForthLinked.exampleInst
  word := 0
  noImports := rfl
  prepared := example_prepared e
  exported := rfl
  typed := rfl

end Silmaril.Wasm.ForthVMComponent.Linked
