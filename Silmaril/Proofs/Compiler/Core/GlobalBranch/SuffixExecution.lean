module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Suffix.Defs
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Execution.Thms
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Thms
import Silmaril.Compiler.Core.Verified.GlobalBranch.Return.Thms
import Silmaril.Cerberus.Core.MemoryTrace.IntSlot.Routed.Thms
import Silmaril.Cerberus.Core.MemoryTrace.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed

open Core Core.Dynamics Core.MemoryTrace Core.MemoryTrace.IntSlot Guard
open Silmaril.Compile.Core.Verified.ConvInt

variable {p : TypedProfile.FileProjection}

/-- The suffix entry from execution uses the enclosing procedure's map;
its equality to the child map is an already checked no-label fact. -/
theorem suffixEntryProof (q : Selected p) (base : Env) (id addr : Int) (m : Mem.Concrete.State) :
    q.suffixEntry (slotEnv p base id addr) m = q.erasedSuffix.entry base m id addr := by
  unfold Selected.suffixEntry Erased.entry
  rw [q.stack_eq]
  rfl

private theorem armFits {q : Selected p} (s : CheckedSuffix q) (b : Bool) : IsInt (s.arms b).arm.literal := by
  cases b
  · exact s.noFits
  · exact s.yesFits

theorem linksProof {q : Selected p} (s : CheckedSuffix q) {file : Program} {labels : Labels} {base : Env}
    {id addr old : Int} {m : Mem.Concrete.State} (init : Mem.Concrete.InitializedInt.Holds m id addr old)
    (integerRuntime : isConvInt file q.suffix.integerConverter = true)
    (loadedRuntime : isConvLoadedIntUsing file p.converter q.suffix.integerConverter = true) :
    ∃ final, ReaderLinks s file labels base id addr old m final := by
  have lookup : (slotEnv p base id addr).lookup p.global.name = some (.object (.pointer (.allocated id addr))) := by
    simp [slotEnv,extendEnv]
  obtain ⟨mid,prefixFits,leading,heldMid⟩ := q.execute (file := file) (labels := labels) lookup init
  obtain ⟨atArm,load,heldArm⟩ := s.guard.linkArm file labels base heldMid s.comparisonFits integerRuntime
  let arm := s.arms q.taken
  have range : IsInt arm.arm.literal := armFits s q.taken
  obtain ⟨atReturn,heldResult,store⟩ := arm.linkStore file labels base heldArm range loadedRuntime
  have same : arm.arm.literal = q.resultValue := arm.literal
  have armRange : IsInt q.resultValue := same ▸ range
  have heldResult' : Mem.Concrete.InitializedInt.Holds atReturn id addr q.resultValue := same ▸ heldResult
  obtain ⟨final,readBack,heldFinal⟩ := s.ret.linkReturn s.arms file labels base (old := q.value)
    heldResult' armRange loadedRuntime
  have store' : LinkedStep file labels id addr (.write q.resultValue armRange) q.value
      (s.guard.armEntry base atArm id addr q.value) (s.guard.afterArm base atReturn id addr q.value) := by
    simpa only [← same] using store
  exact ⟨final,⟨mid,atArm,atReturn,prefixFits,armRange,leading.singletonLink,heldMid,load,heldArm,
    store',heldResult',readBack,heldFinal⟩⟩

theorem completeProof {q : Selected p} (s : CheckedSuffix q) {file : Program} {labels : Labels} {base : Env}
    {id addr old : Int} {m : Mem.Concrete.State} (init : Mem.Concrete.InitializedInt.Holds m id addr old)
    (integerRuntime : isConvInt file q.suffix.integerConverter = true)
    (loadedRuntime : isConvLoadedIntUsing file p.converter q.suffix.integerConverter = true) :
    ∃ final, Completed q file labels base id addr old m final := by
  obtain ⟨final,links⟩ := linksProof (labels := labels) (base := base) s init integerRuntime loadedRuntime
  obtain ⟨mid,_,_,prefixFits,armRange,leading,heldMid,load,heldArm,store,heldResult,readBack,heldFinal⟩ := links.links
  have tail : RoutedPlan file labels id addr (q.suffixEntry (slotEnv p base id addr) mid) q.value
      [.read,.write q.resultValue armRange,.read] ⟨.value (specified q.resultValue),[],final⟩ := by
    rw [suffixEntryProof]
    exact .cons heldMid load (.cons heldArm store (.cons heldResult readBack (.nil heldFinal)))
  have replay := (RoutedPlan.cons init leading tail).replay
  exact ⟨final,⟨prefixFits,armRange,replay.1⟩,replay.2.1.trans (returnTerminal file labels q.resultValue final),heldFinal⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed
