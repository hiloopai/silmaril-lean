module

public import Silmaril.Project.Formats.Halting.Defs
public import Silmaril.Project.Formats.Component.Defs
public import Silmaril.Project.Shapes.ComponentTest.Defs
public import Silmaril.Wasm.Institution.Halting.Defs

/-!
# Halting at parsed WebAssembly artifacts

Core notations use the existing Core module AST and the same validated call.
Lowered component binaries use the instantiation-aware strategy of the existing
component test shapes. This observes a first export call after a fixed ready
instantiation play under a host that answers imports as specified. A reply or
trap completes the call. The component binary parser and lowering determine the
supported subset of the component model.
-/

@[expose] public section

namespace Silmaril.Project.Formats.Halting

open Silmaril.Games Silmaril.Games.Inst
open Silmaril.Logic.Halting
open Silmaril.Project.Shapes.ComponentTest (Call TraceOf)
open Silmaril.Wasm
open Silmaril.Wasm.Component
open Silmaril.Wasm.Execution.Core (HostSemantics)
open Silmaril.Wasm.Halting (CoreCall coreComputation coreFamily)
open Silmaril.Wasm.Numerics (Profile)

variable {H : Type} {T : ArtifactType}

/-- Read a Core module notation such as wasm.binary.core or wat.sexp using the
validated invocation of the module it parses. -/
def coreNotation (F : Format T Module) (P : Profile) (host : HostSemantics H) :
    ModelFamily.{0} :=
  F.haltingFamily CoreCall.source (coreComputation P host)

/-- Parsed Core notations reduce to the same native call, including its store and arguments. -/
def coreNotationTransport (F : Format T Module) (P : Profile) (host : HostSemantics H) :
    Transport (coreNotation F P host) (coreFamily P host) :=
  F.haltingTransport CoreCall.source (coreComputation P host)

/-- A first export call of a lowered component after the given successful
instantiation. The host is fixed for both phases of the play. -/
structure ComponentIRCall (P : Profile) where
  source : Comp Binary.CoreMod
  host : sigU.Op → Option Payload
  instCalls : List Call
  instAnswered : TraceOf host instCalls
  ready : instPlay (F := sigU) instCalls .ready ∈ source.denI (Binary.coreModSemI P)
  exportIdx : Fin source.exports.length
  args : List Val
  typed : ValTy.checkList source.exports[exportIdx].ty.params args = true

/-- The call at the existing instantiable strategy's export interface. -/
def ComponentIRCall.question {P : Profile} (p : ComponentIRCall P) : sigU.Op :=
  (p.exportIdx.val, .vals p.args)

/-- Observe a finite play ending in a reply after the ready prefix. The witness
records the import calls during the export and its final reply. -/
def componentIRComputation (P : Profile) : Computation.{0, 0} (ComponentIRCall P) where
  Witness _ := List Call × Option Payload
  accepts p w :=
    TraceOf p.host w.1 ∧
      instPlay (F := sigU) p.instCalls .ready ++ [askEx p.question] ++
        (w.1.flatMap fun c => [.inl (.ask c.1), .inl (.ans c.1 c.2)]) ++
        [ansEx p.question w.2] ∈ p.source.denI (Binary.coreModSemI P)

/-- A halting problem for a binary that the existing component format lowers
to the source of the selected export call. -/
abbrev ComponentBinaryCall (P : Profile) :=
  Format.ParsedProblem wasmComponentIR (ComponentIRCall.source (P := P))

/-- The execution model for successfully lowered component binaries. -/
def componentBinaryFamily (P : Profile) : ModelFamily.{0} :=
  wasmComponentIR.haltingFamily ComponentIRCall.source (componentIRComputation P)

/-- Forget the component binary while retaining the chosen execution problem. -/
def componentBinaryTransport (P : Profile) :
    Transport (componentBinaryFamily P) (ModelFamily.single (componentIRComputation P)) :=
  wasmComponentIR.haltingTransport ComponentIRCall.source (componentIRComputation P)

end Silmaril.Project.Formats.Halting
