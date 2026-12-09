module

public import Silmaril.Compiler.Core.Verified.GlobalReader.Initializer.Defs
import Silmaril.Compiler.Core.Verified.GlobalReader.Allocate.Thms

@[expose] public section
namespace Silmaril.Compiler.Core.Verified.GlobalReader.Initializer
open Silmaril.Cerberus Core Core.Dynamics Bmc.GlobalScalarInit Bmc.GlobalScalarInit.BodyRead
open Silmaril.Compile.Core.Verified
open Silmaril.Logic.Smt (Model)

variable {typed : TypedFile} {converter fn : Sym} {runtime : Program}
  {seed : Mem.Concrete.State} {env : Env}
  {p : Allocate.Prepared typed converter fn runtime seed env}

/-- Accepted execution is a trace of the ordinary Core LTS on the selected
initializer spine, and carries its original memory-action labels. -/
theorem Executed.trace (e : Executed p) :
    let r := run runtime ∅ e.fuel (start e.body env seed)
    (lts runtime ∅).MTr (start e.body env seed) r.actions r.finalState :=
  run_sound ..

/-- Compose the staged reader theorem on the actual initializer trace's final
memory, not the direct allocation/store helper's result. -/
theorem Executed.stagedReturn (e : Executed p) {thread : Nat}
    (g : Smt.Profile p.reader.inner thread) (c : Smt.Staged.Compiled g) {ρ : Model}
    (satisfied : (Smt.Staged.script g c).Holds ρ) (labels : Labels) (caller : List Frame)
    (locations : p.reader.shape.returnLocations {p.reader.shape.loadMemory e.memory with lastUsed := some p.id} = true) :
    let z := Bmc.WitnessSmt.readInt ρ Smt.readName
    z = p.source.shape.literal ∧
      PureEval.Reaches runtime labels (p.reader.shape.entryState (entryEnv p.reader.inner.global env) caller e.memory)
        ⟨.value (.loaded (.specified (.integer z))), caller,
          {p.reader.shape.loadMemory e.memory with lastUsed := some p.id}⟩ := by
  obtain ⟨literal, reached⟩ := GlobalReader.stagedFromInitialized p.reader g c satisfied runtime labels caller
    e.memory p.id p.addr p.pointer e.initialized locations p.checkedReader
  exact ⟨literal.trans p.literal, reached⟩

/-- The reader-independent slot certificate carries the actual Raw initializer trace. -/
theorem SlotRun.trace {source : Selected} (e : SlotRun source runtime seed env) :
    let r := run runtime ∅ e.fuel (start e.body env seed)
    (lts runtime ∅).MTr (start e.body env seed) r.actions r.finalState :=
  run_sound ..

end Silmaril.Compiler.Core.Verified.GlobalReader.Initializer
