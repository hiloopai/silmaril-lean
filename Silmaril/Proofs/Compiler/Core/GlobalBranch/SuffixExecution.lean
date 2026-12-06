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

theorem terminalLinksProof {c : ReaderContext} {e : Erased c} (s : CheckedReader e)
    {file : Program} {labels : Labels} {base : Env} {id addr old : Int} {m : Mem.Concrete.State}
    (init : Mem.Concrete.InitializedInt.Holds m id addr old)
    (integerRuntime : isConvInt file c.reader.integerConverter = true)
    (loadedRuntime : isConvLoadedIntUsing file c.projection.converter c.reader.integerConverter = true) :
    ∃ final, TerminalLinks s file labels base id addr old m final := by
  obtain ⟨atArm,load,heldArm⟩ := s.guard.linkArm file labels base init s.comparisonFits integerRuntime
  let b := old == c.reader.compare
  let arm := s.armsFor b
  have range : IsInt arm.arm.literal := by
    change IsInt (s.armsFor b).arm.literal
    generalize b = branch
    cases branch
    · exact s.noFits
    · exact s.yesFits
  obtain ⟨atReturn,heldResult,store⟩ := arm.linkStore file labels base heldArm range loadedRuntime
  have same : arm.arm.literal = readerResult c.reader old := arm.literal
  have fits : IsInt (readerResult c.reader old) := same ▸ range
  have heldResult' : Mem.Concrete.InitializedInt.Holds atReturn id addr (readerResult c.reader old) := same ▸ heldResult
  obtain ⟨final,readBack,heldFinal⟩ := s.ret.linkReturn s.armsFor file labels base (old := old)
    heldResult' fits loadedRuntime
  have store' : LinkedStep file labels id addr (.write (readerResult c.reader old) fits) old
      (s.guard.armEntry base atArm id addr old) (s.guard.afterArm base atReturn id addr old) := by
    simpa only [← same] using store
  exact ⟨final,⟨atArm,atReturn,fits,load,heldArm,store',heldResult',readBack,heldFinal⟩⟩

theorem linksProof {q : Selected p} (s : CheckedSuffix q) {file : Program} {labels : Labels} {base : Env}
    {id addr old : Int} {m : Mem.Concrete.State} (init : Mem.Concrete.InitializedInt.Holds m id addr old)
    (integerRuntime : isConvInt file q.suffix.integerConverter = true)
    (loadedRuntime : isConvLoadedIntUsing file p.converter q.suffix.integerConverter = true) :
    ∃ final, ReaderLinks s file labels base id addr old m final := by
  have lookup : (slotEnv p base id addr).lookup p.global.name = some (.object (.pointer (.allocated id addr))) := by
    simp [slotEnv,extendEnv]
  obtain ⟨mid,prefixFits,leading,heldMid⟩ := q.execute (file := file) (labels := labels) lookup init
  let checked : CheckedReader q.erasedSuffix := ⟨s.guard,s.yes,s.no,s.ret,s.comparisonFits,s.yesFits,s.noFits⟩
  obtain ⟨final,ls⟩ := terminalLinksProof (file := file) (labels := labels) (base := base) checked
    heldMid integerRuntime loadedRuntime
  obtain ⟨atArm,atReturn,armRange,load,heldArm,store,heldResult,readBack,heldFinal⟩ := ls.links
  exact ⟨final,⟨mid,atArm,atReturn,prefixFits,armRange,leading.singletonLink,heldMid,load,heldArm,
    store,heldResult,readBack,heldFinal⟩⟩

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
