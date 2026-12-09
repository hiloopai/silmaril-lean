module

public import Silmaril.Cerberus.Mem.InitializedInt.Defs
public import Silmaril.Compiler.Core.Verified.GlobalReader.Thms
import Silmaril.Cerberus.Mem.InitializedInt.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper.Entry.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.Staged.Thms

@[expose] public section
namespace Silmaril.Compiler.Core.Verified.GlobalReader.InitializedProofs
open Silmaril.Cerberus Core Core.Dynamics Bmc.GlobalScalarInit Bmc.GlobalScalarInit.BodyRead
open Silmaril.Compile.Core.Verified
open Silmaril.Logic.Smt (Model)
open Mem.Concrete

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
          {p.shape.loadMemory m with lastUsed := some id}⟩ := by
  obtain ⟨_, _, lit, _⟩ := Smt.Staged.readout g c satisfied
  have atLoad : InitializedInt.Holds (p.shape.loadMemory m) id addr (Bmc.WitnessSmt.readInt ρ Smt.readName) := by
    rw [lit, p.shape.loadMemory_shape]
    exact initialized.location _
  refine stagedEntryToReturn p g c satisfied file labels caller m _ id addr 4
    (-2147483648) 2147483647 ?_ ?_ locations checked (InitializedInt.bounds _) atLoad.bounded
  · rw [selected]
    exact atLoad.load _ _
  · rw [selected]
    exact atLoad.access _ _

end Silmaril.Compiler.Core.Verified.GlobalReader.InitializedProofs
