module

public import Silmaril.Cerberus.Mem.InitializedInt.Defs
public import Silmaril.Compiler.Core.Verified.GlobalReader.Thms
import Silmaril.Proofs.Compiler.Core.GlobalReaderInitialized
import Silmaril.Cerberus.Mem.InitializedInt.Thms

@[expose] public section
namespace Silmaril.Compiler.Core.Verified.GlobalReader
open Silmaril.Cerberus Core Core.Dynamics Bmc.GlobalScalarInit Bmc.GlobalScalarInit.BodyRead
open Silmaril.Compile.Core.Verified
open Silmaril.Logic.Smt (Model)
open Mem.Concrete

/-- The staged read equals the selected initializer. The independently
initialized footprint supplies the physical read and access, including after
entry's diagnostic updates. `selected` identifies the concrete slot; it is not
an allocator or startup correspondence theorem. -/
theorem stagedFromInitialized {typed : TypedFile} {converter fn : Sym} {o : Observations} {env : Env}
    (p : Wrapper.Prepared typed converter fn o env) {thread : Nat}
    (g : Smt.Profile p.inner thread) (c : Smt.Staged.Compiled g) {ρ : Model}
    (satisfied : (Smt.Staged.script g c).Holds ρ)
    (file : Program) (labels : Labels) (caller : List Frame) (m : Mem.Concrete.State) (id addr : Int)
    (selected : p.pointer = .allocated id addr)
    (initialized : InitializedInt.Holds m id addr p.inner.global.sourceDecl.shape.literal)
    (locations : p.shape.returnLocations {p.shape.loadMemory m with lastUsed := some id} = true)
    (checked : ConvInt.isConvLoadedInt file p.shape.control.converter = true) :
    let z := Bmc.WitnessSmt.readInt ρ Smt.readName
    z = p.inner.global.sourceDecl.shape.literal ∧
      PureEval.Reaches file labels (p.shape.entryState (entryEnv p.inner.global env) caller m)
        ⟨.value (.loaded (.specified (.integer z))), caller,
          {p.shape.loadMemory m with lastUsed := some id}⟩ :=
  InitializedProofs.stagedFromInitialized p g c satisfied file labels caller m id addr selected
    initialized locations checked

/-- A successful typed initializer store and a footprint-preserving frame
are sufficient to supply the initialized entry relation. -/
theorem stagedFromStore {typed : TypedFile} {converter fn : Sym} {o : Observations} {env : Env}
    (p : Wrapper.Prepared typed converter fn o env) {thread : Nat}
    (g : Smt.Profile p.inner thread) (c : Smt.Staged.Compiled g) {ρ : Model}
    (satisfied : (Smt.Staged.script g c).Holds ρ)
    (file : Program) (labels : Labels) (caller : List Frame) (before written m : Mem.Concrete.State)
    (id addr : Int) (storeAnn : List Annot) (selected : p.pointer = .allocated id addr)
    (aligned : addr % 4 = 0) (live : LiveInt before id addr)
    (bounded : IntRange p.inner.global.sourceDecl.shape.literal)
    (stored : storeTyped (PureEval.tagsOf file before) before (Mem.Concrete.intType storeAnn)
      p.pointer (.integer (.signed .int) p.inner.global.sourceDecl.shape.literal) = .ok ((addr, 4), written))
    (frame : InitializedInt.Preserved written m id addr)
    (locations : p.shape.returnLocations {p.shape.loadMemory m with lastUsed := some id} = true)
    (checked : ConvInt.isConvLoadedInt file p.shape.control.converter = true) :
    let z := Bmc.WitnessSmt.readInt ρ Smt.readName
    z = p.inner.global.sourceDecl.shape.literal ∧
      PureEval.Reaches file labels (p.shape.entryState (entryEnv p.inner.global env) caller m)
        ⟨.value (.loaded (.specified (.integer z))), caller,
          {p.shape.loadMemory m with lastUsed := some id}⟩ :=
  stagedFromInitialized p g c satisfied file labels caller m id addr selected
    ((InitializedInt.of_store aligned live bounded (selected ▸ stored)).preserved frame) locations checked

end Silmaril.Compiler.Core.Verified.GlobalReader
