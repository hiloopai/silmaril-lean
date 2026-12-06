module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Return.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Store.Thms
import Silmaril.Proofs.Compiler.Core.GlobalBranch.Return.Correctness

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Guard

open Core Core.Dynamics Core.PureEval MemoryTrace
open Silmaril.Compile.Core.Verified.ConvInt

/-- The exact load action from the actual return subtree at the typed reader path. -/
theorem SelectedReturn.occurrence {c : ReaderContext} {e : Erased c} {s : SelectedPrefix e} (r : SelectedReturn s) :
    CoreActionMetadata.occurrences [0,1] s.spine.ret = [(c.reader.resultPath, finalAction r.load)] :=
  r.occurrenceProof

theorem SelectedReturn.linkReturn {c : ReaderContext} {e : Erased c} {s : SelectedPrefix e}
    (r : SelectedReturn s) (arms : ∀ b, CheckedArm s b)
    (file : Program) (labels : Labels) (base : Env) {m : Mem.Concrete.State} {id addr old value : Int}
    (held : Mem.Concrete.InitializedInt.Holds m id addr value) (fits : IsInt value)
    (runtime : isConvLoadedIntUsing file c.projection.converter c.reader.integerConverter = true) :
    ∃ final, MemoryTrace.IntSlot.LinkedStep file labels id addr .read value (s.afterArm base m id addr old)
      ⟨.value (specified value),[],final⟩ ∧ Mem.Concrete.InitializedInt.Holds final id addr value :=
  r.linkReturnProof arms file labels base held fits runtime

theorem returnTerminal (file : Program) (labels : Labels) (value : Int) (m : Mem.Concrete.State) :
    Run file labels ⟨.value (specified value),[],m⟩ [] (definedReturn value m) :=
  returnTerminalProof file labels value m

/-- From the real post-arm continuation, read the written slot and transfer to
its lexical saved return. No other memory operation occurs in this segment. -/
theorem SelectedReturn.tracesReturn {c : ReaderContext} {e : Erased c} {s : SelectedPrefix e}
    (r : SelectedReturn s) (arms : ∀ b, CheckedArm s b)
    (file : Program) (labels : Labels) (base : Env) {m : Mem.Concrete.State} {id addr old value : Int}
    (held : Mem.Concrete.InitializedInt.Holds m id addr value) (fits : IsInt value)
    (runtime : isConvLoadedIntUsing file c.projection.converter c.reader.integerConverter = true) :
    ∃ final, Run file labels (s.afterArm base m id addr old) ["Load"] (definedReturn value final) ∧
      Mem.Concrete.InitializedInt.Holds final id addr value :=
  r.tracesReturnProof arms file labels base held fits runtime

/-- Chosen-schedule adequacy from actual erased entry to the defined Raw
ending. The single store transition is exposed inside the same trace split. -/
theorem SelectedReturn.entryToReturn {c : ReaderContext} {e : Erased c} {s : SelectedPrefix e}
    (r : SelectedReturn s) (arms : ∀ b, CheckedArm s b)
    (file : Program) (labels : Labels) (base : Env) {m : Mem.Concrete.State} {id addr old : Int}
    (held : Mem.Concrete.InitializedInt.Holds m id addr old)
    (comparisonFits : IsInt c.reader.compare)
    (storeFits : IsInt (arms (old == c.reader.compare)).arm.literal)
    (integerRuntime : isConvInt file c.reader.integerConverter = true)
    (loadedRuntime : isConvLoadedIntUsing file c.projection.converter c.reader.integerConverter = true) :
    let value := (if old == c.reader.compare then c.reader.yes else c.reader.no).literal
    ∃ final before after, Mem.Concrete.InitializedInt.Holds final id addr value ∧
      Run file labels (e.entry base m id addr) ["Load"] before ∧
      (lts file labels).Tr before (.memory "Store") after ∧ ArmCommit addr value before after ∧
      Run file labels after ["Load"] (definedReturn value final) ∧
      Run file labels (e.entry base m id addr) ["Load", "Store", "Load"] (definedReturn value final) :=
  r.entryToReturnProof arms file labels base held comparisonFits storeFits integerRuntime loadedRuntime

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Guard
