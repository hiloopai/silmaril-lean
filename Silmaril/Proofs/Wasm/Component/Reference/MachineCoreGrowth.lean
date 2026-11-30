module

public import Silmaril.Wasm.Component.Reference.Machine.CoreGrowth.Defs
public import Silmaril.Wasm.Component.Reference.Canon.Context.Defs
public import Silmaril.Wasm.Component.Reference.Canon.Dispatch.Defs
import Silmaril.Wasm.Component.Reference.Machine.Config.Thms
import Silmaril.Wasm.Component.Reference.Machine.Step.Thms
import Silmaril.Wasm.Component.Reference.Engine.Core3.StepLaws.Grows.Defs
import Silmaril.Wasm.Component.Reference.Engine.Core3.Store.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Component.Reference.MachineCoreGrowth

open Silmaril.Wasm Silmaril.Wasm.Component Silmaril.Wasm.Component.Engine Silmaril.Wasm.Component.Canon
  Silmaril.Wasm.Component.Runtime Silmaril.Wasm.Component.Machine
open Silmaril.Wasm.Execution.Core

variable {grow : SingleThreaded.GrowOracle} {Host : Type}
  {profile : ProfileKind} {ready : HostReady Host}
  {dispatch : Call (core3 grow) → P (core3 grow) Host (Ret (core3 grow))}
  {before after : Config (core3 grow) Host} {label : Label (core3 grow) Host}
  {trace : List (Label (core3 grow) Host)}

theorem writeMemSt_grows (core : (core3 grow).Store (CanonHost (core3 grow)))
    (memory ptr : Nat) (bytes : ByteArray) :
    Core3.Grows core (((core3 grow).memWrite? core memory ptr bytes).getD core) := by
  change Core3.Grows core ((SingleThreaded.memWrite? core memory ptr bytes).getD core)
  cases wrote : SingleThreaded.memWrite? core memory ptr bytes with
  | none => exact Core3.Grows.refl _
  | some _ => exact Core3.memWrite?_grows wrote

private theorem op_grows (operation : Op (core3 grow) Host) : CoreOpGrows operation := by
  cases operation <;> try exact True.intro
  case memWrite memory ptr bytes => exact fun core => writeMemSt_grows core memory ptr bytes
  case allocHost type host =>
    intro core
    exact Core3.allocHost_grows (s := core) (ft := type) (h := host) (Prod.eta _).symm
  case prepare md imports =>
    intro core
    unfold prepareCore
    split
    · rename_i prepared
      exact Core3.prepareE?_grows prepared
    · exact Core3.Grows.refl _

theorem program_growing {Result : Type} (program : P (core3 grow) Host Result) : CoreGrowing program := by
  induction program with
  | pure value => exact .pure value
  | op operation _ next => exact .op (op_grows operation) next

theorem step_grows (step : Step profile ready dispatch before label after)
    (updates : CoreUpdateGrows before) : Core3.Grows before.core after.core := by
  cases step <;> try exact Core3.Grows.refl _
  case hostDone =>
    unfold StepDefs.hostFinish
    split <;> exact Core3.Grows.refl _
  case coreInternal internal => exact Core3.internal_grows internal
  case memWrite focused => exact (by simpa only [CoreUpdateGrows, focused] using updates : CoreOpGrows (.memWrite ..)) _
  case allocHost focused => exact (by simpa only [CoreUpdateGrows, focused] using updates : CoreOpGrows (.allocHost ..)) _
  case prepare focused => exact (by simpa only [CoreUpdateGrows, focused] using updates : CoreOpGrows (.prepare ..)) _
  case emit =>
    unfold StepDefs.observe
    split <;> exact Core3.Grows.refl _

theorem update_of_inv {thread segments rest} (program : P (core3 grow) Host (Ret (core3 grow)))
    (focused : before.ctl = ⟨thread, .prog program, segments⟩ :: rest)
    (preserves : CoreGrowing program) :
    CoreUpdateGrows before := by
  rw [CoreUpdateGrows, focused]
  cases program with
  | pure => trivial
  | op _ _ => cases preserves with | op update _ => exact update

theorem steps (run : CoreGrowthSteps profile ready dispatch before trace after) :
    Steps profile ready dispatch before trace after := by
  induction run with
  | refl => exact .refl _
  | cons _ step _ tail => exact .cons step tail

theorem of_steps (run : Steps profile ready dispatch before trace after) :
    CoreGrowthSteps profile ready dispatch before trace after := by
  induction run with
  | refl => exact .refl _
  | @cons first _ _ _ _ step _ tail =>
    refine .cons ?_ step tail
    cases focused : first.ctl with
    | nil => simp [CoreUpdateGrows, focused]
    | cons active rest =>
      rcases active with ⟨thread, focus, segments⟩
      cases focus with
      | core => simp [CoreUpdateGrows, focused]
      | prog program => exact update_of_inv program focused (program_growing program)

theorem of_core_steps (run : Steps profile ready dispatch before trace after)
    (coreOnly : ∀ label ∈ trace, label = .core) :
    CoreGrowthSteps profile ready dispatch before trace after ∧ after.host = before.host := by
  induction run with
  | refl => exact ⟨.refl _, rfl⟩
  | cons step _ tail =>
    have atCore := coreOnly _ (.head _)
    subst atCore
    obtain ⟨certified, hostEq⟩ := tail (fun label member => coreOnly label (.tail _ member))
    refine ⟨.cons ?_ step certified, hostEq.trans ?_⟩ <;> cases step
    · rename_i focused _ _ _
      simp [CoreUpdateGrows, focused]
    · rfl

theorem realloc_local_grows (ready : HostReady Host) (host : HostImpl (core3 grow) Host)
    (context : LiftLowerContext (core3 grow)) (old oldLen align newLen : Nat) :
    CoreGrowing (specDispatch ready host (.reallocate context old oldLen align newLen)) :=
  program_growing _

theorem allocator_dispatch_growing (ready : HostReady Host) (host : HostImpl (core3 grow) Host)
    {call : Call (core3 grow)} (_kind : AllocatorCall call) : CoreGrowing (specDispatch ready host call) :=
  program_growing _

theorem embedder_dispatch_growing (ready : HostReady Host) (host : HostImpl (core3 grow) Host)
    (name : String) (type : V1.FuncType) (args : List FlatValue)
    (_embedder : CoreGrowing (host.embedder name type args)) :
    CoreGrowing (specDispatch ready host (.hostCallout (.embedder name type) args)) :=
  program_growing _

theorem grows (run : CoreGrowthSteps profile ready dispatch before trace after) :
    Core3.Grows before.core after.core := by
  induction run with
  | refl => exact .refl _
  | cons updates step _ tail => exact (step_grows step updates).trans tail

theorem append {middle : Config (core3 grow) Host} {suffix : List (Label (core3 grow) Host)}
    (prefixSteps : CoreGrowthSteps profile ready dispatch before trace middle)
    (suffixSteps : CoreGrowthSteps profile ready dispatch middle suffix after) :
    CoreGrowthSteps profile ready dispatch before (trace ++ suffix) after := by
  induction prefixSteps with
  | refl => exact suffixSteps
  | cons updates step _ tail => exact .cons updates step (tail suffixSteps)

theorem linked_region (run : CoreGrowthSteps profile ready dispatch before trace after)
    (context : LiftLowerContext (core3 grow)) {memory start length size : Nat} {width : AddrType}
    (linked : context.opts.memory = some memory)
    (present : (core3 grow).memAddrType? before.core memory = some width)
    (sized : (core3 grow).memSize? before.core memory = some size)
    (bounds : start + length ≤ size) :
    ptrTypeIn ((core3 grow).view before.core) context = width ∧
      ptrTypeIn ((core3 grow).view after.core) context = width ∧
      ∃ reachedSize, (core3 grow).memSize? after.core memory = some reachedSize ∧
        size ≤ reachedSize ∧ start + length ≤ reachedSize := by
  have growth := grows run
  have reached := growth.memAddrType present
  obtain ⟨reachedSize, sized', larger⟩ := growth.memSize sized
  refine ⟨?_, ?_, reachedSize, sized', larger, bounds.trans larger⟩
  · simp [ptrTypeIn, CanonOpts.ptrType, CoreEngine.view, linked, present]
  · change (core3 grow).memAddrType? after.core memory = some width at reached
    simp [ptrTypeIn, CanonOpts.ptrType, CoreEngine.view, linked, reached]

open StepDefs

private theorem continuation {op : Op (core3 grow) Host}
    {next : (Eff (core3 grow) Host).Resp op → P (core3 grow) Host (Ret (core3 grow))}
    (growing : CoreGrowing (.op op next)) (result : (Eff (core3 grow) Host).Resp op) :
    CoreGrowing (next result) := by
  cases growing with
  | op _ tails => exact tails result

private theorem split_control {active : Activation (core3 grow) Host} {rest}
    (growing : before.CoreGrowing) (focused : before.ctl = active :: rest) :
    active.CoreGrowing ∧ ∀ other ∈ rest, Activation.CoreGrowing other :=
  List.forall_mem_cons.mp (focused ▸ growing.1)

private theorem change_focus {active next : Activation (core3 grow) Host} {rest}
    (growing : before.CoreGrowing) (focused : before.ctl = active :: rest)
    (update : active.CoreGrowing → next.CoreGrowing) (store : CStore (core3 grow))
    (core : (core3 grow).Store (CanonHost (core3 grow)) := before.core) :
    Config.CoreGrowing { before with store, core, ctl := next :: rest } :=
  ⟨List.forall_mem_cons.mpr ⟨update (split_control growing focused).1,
    (split_control growing focused).2⟩, growing.2⟩

private theorem after_op {thread segments op next}
    (growing : Activation.CoreGrowing (grow := grow) (Host := Host)
      ⟨thread, .prog (.op op next), segments⟩) (result : (Eff (core3 grow) Host).Resp op) :
    Activation.CoreGrowing ⟨thread, .prog (next result), segments⟩ :=
  ⟨continuation growing.1 result, growing.2⟩

private theorem set_saved
    (saved : ∀ thread active, before.cont? thread = some active → Activation.CoreGrowing active)
    {thread : ThreadId} {value : Option (Activation (core3 grow) Host)}
    (install : ∀ active, value = some active → Activation.CoreGrowing active) :
    ∀ target active, (before.setCont thread value).cont? target = some active → Activation.CoreGrowing active := by
  intro target active found
  by_cases equal : target = thread
  · subst target
    exact install _ (by simpa only [Config.cont?_setCont_self] using found)
  · exact saved _ _ (by simpa only [Machine.Config.cont?_setCont_ne _ _ _ _ equal] using found)

private theorem new_host (growing : before.CoreGrowing) {program : P (core3 grow) Host (Ret (core3 grow))}
    (certified : CoreGrowing program) : Config.CoreGrowing { before with ctl := [.ofProg none program] } :=
  ⟨List.forall_mem_cons.mpr ⟨⟨certified, fun _ absent => nomatch absent⟩,
    fun _ absent => nomatch absent⟩, growing.2⟩

theorem control_growing (step : Step profile ready dispatch before label after)
    (growing : before.CoreGrowing) (install : CoreGrowthInstall dispatch before label) :
    after.CoreGrowing := by
  cases step with
  | popProg focused =>
    refine change_focus growing focused ?_ _
    exact fun current => ⟨current.2 _ List.mem_cons_self _, fun _ inside => current.2 _ (List.mem_cons_of_mem _ inside)⟩
  | popCore focused =>
    refine change_focus growing focused ?_ _
    exact fun current => ⟨current.2 _ List.mem_cons_self, fun _ inside => current.2 _ (List.mem_cons_of_mem _ inside)⟩
  | threadExit focused => exact ⟨(split_control growing focused).2, growing.2⟩
  | hostDone focused =>
    unfold hostFinish
    split <;> exact ⟨(split_control growing focused).2, growing.2⟩
  | call focused =>
    refine change_focus growing focused ?_ _
    intro current
    refine ⟨?_, List.forall_mem_cons.mpr ⟨continuation current.1, current.2⟩⟩
    simpa only [Focus.CoreGrowing, CoreGrowthInstall, focused] using install
  | callCore focused =>
    refine change_focus growing focused ?_ _
    exact fun current => ⟨continuation current.1, current.2⟩
  | coreInternal focused _ _ =>
    refine change_focus growing focused ?_ _ _
    exact fun current => current
  | coreReturned focused _ =>
    refine change_focus growing focused ?_ _
    exact fun current => ⟨current.1 _, current.2⟩
  | coreTrap _ _ => exact ⟨(fun _ absent => nomatch absent), growing.2⟩
  | coreCallout focused calling =>
    refine change_focus growing focused ?_ _
    intro current
    refine ⟨?_, List.forall_mem_cons.mpr ⟨current.1, current.2⟩⟩
    simpa only [Focus.CoreGrowing, CoreGrowthInstall, focused, calling] using install
  | get focused => exact change_focus growing focused (fun current => after_op current _) _
  | modify focused => exact change_focus growing focused (fun current => after_op current ()) _
  | trap _ => exact ⟨(fun _ absent => nomatch absent), growing.2⟩
  | choose result focused _ => exact change_focus growing focused (fun current => after_op current result) _
  | currentThread focused => exact change_focus growing focused (fun current => after_op current _) _
  | newThread focused _ =>
    obtain ⟨current, rest⟩ := split_control growing focused
    refine ⟨List.forall_mem_cons.mpr ⟨after_op current _, rest⟩, set_saved growing.2 ?_⟩
    intro active equal
    cases equal
    refine ⟨?_, fun _ absent => nomatch absent⟩
    simpa only [threadAct, Activation.ofProg, Focus.CoreGrowing, CoreGrowthInstall, focused] using install
  | block focused =>
    obtain ⟨current, rest⟩ := split_control growing focused
    exact ⟨rest, set_saved growing.2 (fun _ equal => Option.some.inj equal ▸ after_op current ())⟩
  | @blockSwitch thread _ _ _ _ _ focused found =>
    obtain ⟨current, rest⟩ := split_control growing focused
    have saved := set_saved growing.2 (thread := thread) (fun _ equal => Option.some.inj equal ▸ after_op current ())
    exact ⟨List.forall_mem_cons.mpr ⟨saved _ _ found, rest⟩, set_saved saved (fun _ absent => nomatch absent)⟩
  | resumeThread focused found =>
    obtain ⟨current, rest⟩ := split_control growing focused
    exact ⟨List.forall_mem_cons.mpr ⟨growing.2 _ _ found,
      List.forall_mem_cons.mpr ⟨after_op current (), rest⟩⟩, set_saved growing.2 (fun _ absent => nomatch absent)⟩
  | hostGet focused => exact change_focus growing focused (fun current => after_op current _) _
  | hostSet focused =>
    obtain ⟨current, rest⟩ := split_control growing focused
    exact ⟨List.forall_mem_cons.mpr ⟨after_op current (), rest⟩, growing.2⟩
  | emit focused =>
    obtain ⟨current, rest⟩ := split_control growing focused
    refine ⟨List.forall_mem_cons.mpr ⟨after_op current (), rest⟩, ?_⟩
    unfold observe
    split <;> exact growing.2
  | fault _ => exact ⟨(fun _ absent => nomatch absent), growing.2⟩
  | readCore focused => exact change_focus growing focused (fun current => after_op current _) _
  | memWrite focused => exact change_focus growing focused (fun current => after_op current ()) _ _
  | allocHost focused => exact change_focus growing focused (fun current => after_op current ()) _ _
  | prepare focused => exact change_focus growing focused (fun current => after_op current ()) _ _
  | hostInvoke _ _ => exact new_host ⟨growing.1, growing.2⟩ (program_growing _)
  | hostTick _ => exact new_host growing (program_growing _)
  | hostCancel _ _ _ => exact new_host ⟨growing.1, growing.2⟩ (program_growing _)
  | hostRun _ => exact new_host growing (program_growing _)

theorem control_update (growing : before.CoreGrowing) : CoreUpdateGrows before := by
  cases focused : before.ctl with
  | nil => simp [CoreUpdateGrows, focused]
  | cons active rest =>
    cases active with
    | mk thread focus segments =>
      cases focus with
      | core => simp [CoreUpdateGrows, focused]
      | prog program => exact update_of_inv program focused (split_control growing focused).1.1

theorem of_installs (run : Steps profile ready dispatch before trace after) (growing : before.CoreGrowing)
    (installs : ∀ {reached next leading label}, Steps profile ready dispatch before leading reached →
      Step profile ready dispatch reached label next → CoreGrowthInstall dispatch reached label) :
    CoreGrowthSteps profile ready dispatch before trace after ∧ after.CoreGrowing := by
  induction run with
  | refl => exact ⟨.refl _, growing⟩
  | cons step _ tail =>
    have install := installs (.refl _) step
    obtain ⟨steps, control⟩ := tail (control_growing step growing install) fun leading next =>
      installs (.cons step leading) next
    exact ⟨.cons (control_update growing) step steps, control⟩

theorem replace_core_focus {thread initial reached next segments rest}
    (growing : before.CoreGrowing)
    (focused : before.ctl = ⟨thread, .core initial next, segments⟩ :: rest)
    (updatedHost : Host) :
    Config.CoreGrowing { before with
      host := updatedHost
      ctl := ⟨thread, .core reached next, segments⟩ :: rest } := by
  obtain ⟨active, tail⟩ := split_control growing focused
  exact ⟨List.forall_mem_cons.mpr ⟨active, tail⟩, growing.2⟩

end Silmaril.Proofs.Wasm.Component.Reference.MachineCoreGrowth
