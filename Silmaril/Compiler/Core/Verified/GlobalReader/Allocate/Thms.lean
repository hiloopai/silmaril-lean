module

public import Silmaril.Compiler.Core.Verified.GlobalReader.Allocate.Defs
import Silmaril.Proofs.Compiler.Core.GlobalReaderAllocate
import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper.Dynamics.Thms

@[expose] public section
namespace Silmaril.Compiler.Core.Verified.GlobalReader.Allocate
open Silmaril.Cerberus Core Core.Dynamics Bmc.GlobalScalarInit Bmc.GlobalScalarInit.BodyRead
open Silmaril.Compile.Core.Verified
open Silmaril.Logic.Smt (Model)
open Mem.Concrete (LiveInt nextIntAddress)

variable {typed : TypedFile} {converter fn : Sym} {runtime : Program} {seed : Mem.Concrete.State} {env : Env}

theorem Prepared.footprint (p : Prepared typed converter fn runtime seed env) :
    p.id = seed.nextId ∧ p.addr = nextIntAddress seed ∧ seed.allocations.lookup p.id = none ∧
      p.addr % 4 = 0 ∧ LiveInt p.created p.id p.addr :=
  Proofs.footprint p

theorem Prepared.belowExisting (p : Prepared typed converter fn runtime seed env)
    {id : Int} {a : Mem.Concrete.Allocation} (found : seed.allocations.lookup id = some a) :
    p.addr + 4 ≤ a.base := by
  rw [p.footprint.2.1]
  exact p.available.2.2.2.2 ⟨id, a⟩ (Finmap.mem_lookup_iff.mp (by change a ∈ seed.allocations.lookup id; simp [found]))

theorem Prepared.pointer (p : Prepared typed converter fn runtime seed env) :
    p.reader.pointer = .allocated p.id p.addr :=
  Proofs.pointer p

/-- The real global reference in the reader is bound to the local allocation result. -/
theorem Prepared.boundPointer (p : Prepared typed converter fn runtime seed env) :
    (entryEnv p.reader.inner.global env).lookup p.reader.shape.load.globalRef =
      some (.object (.pointer (.allocated p.id p.addr))) :=
  p.pointer ▸ p.reader.global_pointer

theorem Prepared.literal (p : Prepared typed converter fn runtime seed env) :
    p.reader.inner.global.sourceDecl.shape.literal = p.source.shape.literal :=
  Proofs.literal p

theorem Prepared.initializedFootprint (p : Prepared typed converter fn runtime seed env) :
    Mem.Concrete.InitializedInt.Holds p.initialized p.id p.addr p.reader.inner.global.sourceDecl.shape.literal :=
  Proofs.initialized p

/-- The conversion at the selected initializer occurrence yields the value
used by the concrete store, once create and literal results are bound. -/
theorem Prepared.initializerConversion (p : Prepared typed converter fn runtime seed env)
    (labels : Labels) (k : List Frame) :
    PureEval.Reaches runtime labels
      ⟨.pureExpr (.mk p.source.shape.ann.convert () (.call (.sym p.source.shape.converter) p.conversionArgs))
        p.conversionEnv, k, p.created⟩
      ⟨.value p.specified, k, p.created⟩ :=
  Proofs.conversion p labels k

/-- Allocator-to-preparation composition for the local typed initializer.
The actual reader entry follows the completed store. Staged satisfaction and
post-load diagnostic stability remain independent premises. -/
theorem Prepared.stagedReturn (p : Prepared typed converter fn runtime seed env) {thread : Nat}
    (g : Smt.Profile p.reader.inner thread) (c : Smt.Staged.Compiled g) {ρ : Model}
    (satisfied : (Smt.Staged.script g c).Holds ρ) (labels : Labels) (caller : List Frame)
    (locations : p.reader.shape.returnLocations
      {p.reader.shape.loadMemory p.initialized with lastUsed := some p.id} = true) :
    let z := Bmc.WitnessSmt.readInt ρ Smt.readName
    z = p.source.shape.literal ∧
      PureEval.Reaches runtime labels (p.reader.shape.entryState (entryEnv p.reader.inner.global env) caller p.initialized)
        ⟨.value (.loaded (.specified (.integer z))), caller,
          {p.reader.shape.loadMemory p.initialized with lastUsed := some p.id}⟩ := by
  obtain ⟨literal, reached⟩ := GlobalReader.stagedFromInitialized p.reader g c satisfied runtime labels caller
    p.initialized p.id p.addr p.pointer p.initializedFootprint locations p.checkedReader
  exact ⟨literal.trans p.literal, reached⟩

end Silmaril.Compiler.Core.Verified.GlobalReader.Allocate
