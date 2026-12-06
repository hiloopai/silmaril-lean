module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Store.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Guard.Thms
import Silmaril.Proofs.Compiler.Core.GlobalBranch.Store.Arm

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Guard

open Core Core.Dynamics Core.PureEval Mem.Concrete MemoryTrace
open Silmaril.Compile.Core.Verified.ConvInt

/-- A check on the exact expression executed, not merely on the Raw label. -/
theorem CheckedArm.occurrence {c : ReaderContext} {e : Erased c} {s : SelectedPrefix e} {taken : Bool}
    (a : CheckedArm s taken) :
    CoreActionMetadata.occurrences (armRoot taken) (if taken then s.spine.yes else s.spine.no) =
      [(storePath (c := c) taken, a.arm.action)] :=
  a.occurrenceProof

theorem CheckedArm.linkStore {c : ReaderContext} {e : Erased c} {s : SelectedPrefix e} {old : Int}
    (a : CheckedArm s (old == c.reader.compare)) (file : Program) (labels : Labels) (base : Env)
    {m : Mem.Concrete.State} {id addr : Int} (held : InitializedInt.Holds m id addr old)
    (fits : IsInt a.arm.literal)
    (runtime : isConvLoadedIntUsing file c.projection.converter c.reader.integerConverter = true) :
    ∃ written, InitializedInt.Holds written id addr a.arm.literal ∧
      IntSlot.LinkedStep file labels id addr (.write a.arm.literal fits) old
        (s.armEntry base m id addr old) (s.afterArm base written id addr old) :=
  a.linkStoreProof file labels base held fits runtime

/-- From entry to completion of the selected arm, the guard load precedes the
single actual Store and there are no memory operations after it in the arm. -/
theorem CheckedArm.tracesStore {c : ReaderContext} {e : Erased c} {s : SelectedPrefix e} {old : Int}
    (a : CheckedArm s (old == c.reader.compare)) (file : Program) (labels : Labels) (base : Env)
    {m : Mem.Concrete.State} {id addr : Int} (held : InitializedInt.Holds m id addr old)
    (comparisonFits : IsInt c.reader.compare) (storeFits : IsInt a.arm.literal)
    (integerRuntime : isConvInt file c.reader.integerConverter = true)
    (loadedRuntime : isConvLoadedIntUsing file c.projection.converter c.reader.integerConverter = true) :
    ∃ written before after, InitializedInt.Holds written id addr a.arm.literal ∧
      Run file labels (e.entry base m id addr) ["Load"] before ∧
      (lts file labels).Tr before (.memory "Store") after ∧ ArmCommit addr a.arm.literal before after ∧
      Run file labels after [] (s.afterArm base written id addr old) :=
  a.tracesStoreProof file labels base held comparisonFits storeFits integerRuntime loadedRuntime

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Guard
