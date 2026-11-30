module

public import Silmaril.Wasm.Game.HandleAccept.Wit.Stored.OwnedMemory.Claims.Core.Scheduled.Plain.Thms
public import Silmaril.Wasm.Game.HandleAccept.Wit.Stored.Endpoints.Record.Sequence.Defs
public import Silmaril.Wasm.Component.Reference.Machine.CoreGrowth.Width.Thms
public import Silmaril.Wasm.Game.HandleAccept.Wit.Stored.OwnedMemory.Claims.Core.Scheduled.PayloadCursor.Defs
import Silmaril.Wasm.Game.HandleAccept.Wit.Stored.OwnedMemory.Claims.Record.Thms
import Silmaril.Wasm.Game.HandleAccept.Wit.Stored.Endpoints.Record.Thms
import Silmaril.Wasm.Component.Reference.Machine.ReturnFrame.Occurrence.Thms

public section

namespace Silmaril.Proofs.Wasm.Game.HandleAccept.Wit.OwnedMemory.Claims.PayloadCursor

open Silmaril.Wasm Silmaril.Wasm.Component Silmaril.Wasm.Component.ABI Silmaril.Wasm.Component.Canon
  Silmaril.Wasm.Component.Engine Silmaril.Wasm.Component.Runtime Silmaril.Wasm.Component.Machine
  Silmaril.Wasm.Execution.Core
open Silmaril.Wasm.Game.HandleAccept.Wit.Stored.Endpoints.RecordLower
open Silmaril.Wasm.Game.HandleAccept.Wit.Stored.Endpoints.Core (LocalIssue)
open Silmaril.Wasm.Game.HandleAccept.Wit.Stored.OwnedMemory.Claims.Core.Scheduled
open Silmaril.Wasm.Game.HandleAccept.Wit
open Silmaril.Wasm.Component.Machine.ReturnFrame.Occurrence

variable {grow : SingleThreaded.GrowOracle} {Host : Type}
  {profile : ProfileKind} {ready : HostReady Host}
  {dispatch : Call (core3 grow) → P (core3 grow) Host (Ret (core3 grow))}
  {before after : Machine.Config (core3 grow) Host} {trace : List (Label (core3 grow) Host)}

theorem check_width (destination : RecordDestination) (core : (core3 grow).Store (CanonHost (core3 grow)))
    (checked : destination.check ((core3 grow).view core) = .ok ()) :
    (core3 grow).memAddrType? core destination.memory = some destination.width := by
  simp only [RecordDestination.check, CoreEngine.view] at checked
  by_contra missing
  simp only [bne_iff_ne, ne_eq, missing, not_false_eq_true, ite_true] at checked
  contradiction

theorem memory_cursor (run : CoreGrowthSteps profile ready dispatch before trace after)
    (destination : RecordDestination) (inst : InstId)
    (checked : destination.check ((core3 grow).view before.core) = .ok ())
    (storeField : Nat → Field → Nat → P (core3 grow) Host Unit)
    (field : Field) (fields : List Field) (cursor index : Nat)
    (finish : Unit → P (core3 grow) Host (Ret (core3 grow))) {thread segments rest}
    (focused : after.ctl = ⟨thread, .prog (memorySequence (ptrType (destination.context inst))
      storeField (field :: fields) cursor index >>= finish), segments⟩ :: rest) :
    let area := layout destination.width field.type
    let ptr := alignTo cursor area.alignment
    CoreGrowthSteps profile ready dispatch after [.tau]
      { after with ctl := ⟨thread, .prog (do
          storeField index field ptr
          let result ← memorySequence (ptrType (destination.context inst)) storeField fields
            (ptr + area.size) (index + 1)
          finish result), segments⟩ :: rest } := by
  let next := fun width => do
    let area := layout width field.type
    let ptr := alignTo cursor area.alignment
    storeField index field ptr
    let result ← memorySequence (ptrType (destination.context inst)) storeField fields
      (ptr + area.size) (index + 1)
    finish result
  apply run.read_width (destination.context inst) rfl (check_width destination before.core checked) next
  simpa only [memorySequence, bind_assoc, next] using focused

theorem list_range_focus (cx : LiftLowerContext (core3 grow)) (area : Layout) (count : Nat)
    (finish : Nat → P (core3 grow) Host (Ret (core3 grow))) :
    (allocateListRange cx area count >>= finish) =
      .op (.call (.reallocate cx 0 0 area.alignment.bytes (count * area.size))) (listRangeResume cx area count finish) := by
  unfold allocateListRange allocate reallocate callNat callRet perform Prog.lift
  simp only [bind_assoc]
  apply congrArg (Prog.op (S := Eff (core3 grow) Host)
    (.call (.reallocate cx 0 0 area.alignment.bytes (count * area.size))))
  funext result
  cases result <;> rfl

theorem list_range_install (cx : LiftLowerContext (core3 grow)) (area : Layout) (count : Nat)
    (finish : Nat → P (core3 grow) Host (Ret (core3 grow))) {thread segments rest}
    (focused : after.ctl = ⟨thread, .prog (allocateListRange cx area count >>= finish),
      segments⟩ :: rest) :
    let request := Call.reallocate cx 0 0 area.alignment.bytes (count * area.size)
    Step profile ready dispatch after .tau { after with ctl :=
      ⟨thread, .prog (dispatch request), .prog (listRangeResume cx area count finish) :: segments⟩ :: rest } := by
  rw [list_range_focus] at focused
  exact Machine.Step.call focused

theorem list_range_body (destination : RecordDestination) (inst : InstId) (area : Layout)
    (count pointer : Nat) (view : CoreEngine.CoreView (core3 grow) (CanonHost (core3 grow)))
    (store : CStore (core3 grow)) (host : Host) (thread : Option ThreadId) :
    Plain.runBody (validateListRange (destination.context inst) area count pointer) view store host (some thread) =
      (store, host, if pointer ≠ alignTo pointer area.alignment then .error (.trapped .unalignedPointer)
        else match view.memSize? destination.memory with
        | none => .error (.trapped (.internal "dangling memory address"))
        | some size => if pointer + count * area.size ≤ size then .ok pointer
            else .error (.trapped .outOfBounds)) := by
  unfold validateListRange
  split
  · rename_i unaligned
    simp [trapIf, unaligned]
    rfl
  · rename_i aligned
    simp [trapIf, aligned]
    change Plain.runBody (.op .readCore (fun current =>
      (orTrap (.internal "dangling memory address") (current.memSize? destination.memory) >>=
        fun size => trapIf (decide (pointer + count * area.size > size)) .outOfBounds) >>=
        fun _ => pure pointer)) view store host (some thread) = _
    rw [Plain.runBody]
    cases sized : view.memSize? destination.memory with
    | none => rfl
    | some size =>
      simp only [orTrap, pure_bind]
      by_cases bounds : pointer + count * area.size ≤ size
      · simp [trapIf, Nat.not_lt.mpr bounds, bounds]
        rfl
      · simp [trapIf, Nat.lt_of_not_ge bounds, bounds]
        rfl

private theorem keepsOccurrence {first last : Config (core3 grow) Host} {labels : List (Label (core3 grow) Host)}
    (kept : ∀ place, Prefix profile ready dispatch first place labels last place) (mark : Option Location) :
    Trail profile ready dispatch first mark labels last mark :=
  match mark with
  | some place => (kept place).toTrail
  | none => Trail.absent (prefix_survives (kept (.active 0 0))).1

theorem list_range_resume (destination : RecordDestination) (inst : InstId) (area : Layout)
    (count pointer : Nat) (finish : Nat → P (core3 grow) Host (Ret (core3 grow)))
    (resume : Ret (core3 grow) → P (core3 grow) Host (Ret (core3 grow)))
    (resumes : resume (.nat pointer) = (validateListRange (destination.context inst) area count pointer >>= finish))
    {thread segments rest}
    (returned : after.ctl = ⟨thread, .prog (.pure (.nat pointer)), .prog resume :: segments⟩ :: rest) :
    let body := validateListRange (destination.context inst) area count pointer
    match (Plain.runBody body ((core3 grow).view after.core) after.store after.host (some thread)).2.2 with
    | .ok value => ∃ labels, (∀ label ∈ labels, label = .tau) ∧
        RangeReturnTrails profile ready dispatch after labels
          { after with ctl := ⟨thread, .prog (finish value), segments⟩ :: rest }
    | .error (.trapped reason) => ∃ count, RangeReturnTrails profile ready dispatch after
        (List.replicate count .tau ++ [.trap reason]) (Machine.StepDefs.trapCfg after) true
    | .error _ => False := by
  let body : P (core3 grow) Host Nat := validateListRange (destination.context inst) area count pointer
  let reached := { after with ctl := ⟨thread, .prog (body >>= finish), segments⟩ :: rest }
  have pop : RangeReturnTrails profile ready dispatch after [.tau] reached := by
    intro mark
    change Trail profile ready dispatch after mark [.tau] reached (mark.bind (Edit.pop : Edit (core3 grow) Host).follow)
    have run := Trail.pop_prog (profile := profile) (ready := ready) (dispatch := dispatch) mark returned
    simpa only [reached, body, resumes] using run
  let view := (core3 grow).view after.core
  have readOnly := list_range_body destination inst area count pointer view after.store after.host thread
  change Plain.runBody body view after.store after.host (some thread) = _ at readOnly
  dsimp only
  generalize answer : (Plain.runBody body view after.store after.host (some thread)).2.2 = verdict
  have evaluation : Plain.runBody body view after.store after.host (some thread) = (after.store, after.host, verdict) := by
    rw [← answer, readOnly]
  cases verdict with
  | ok value =>
    obtain ⟨labels, silent, tail⟩ := Plain.runBody_thread_tracks_all body reached after.store after.host value
      finish thread segments rest profile ready dispatch rfl evaluation
    refine ⟨.tau :: labels, ?_, fun mark => (pop mark).append (keepsOccurrence tail _)⟩
    intro label member
    rcases List.mem_cons.mp member with rfl | member
    · rfl
    · have tested := List.all_eq_true.mp silent label member
      cases label <;> first | rfl | contradiction
  | error issue =>
    cases issue with
    | trapped reason =>
      obtain ⟨count, tail⟩ := Plain.runBody_trap_tracks body reached after.store after.host reason
        finish thread segments rest profile ready dispatch rfl evaluation
      exact ⟨count + 1, fun mark => (pop mark).append (tail _)⟩
    | _ =>
      rw [evaluation] at readOnly
      split at readOnly
      · cases readOnly
      · split at readOnly
        · cases readOnly
        · split at readOnly <;> cases readOnly

theorem list_range_recheck {sig : Stored.Signature} {ready : HostReady (HostState sig)}
    {dispatch : Call (core3 grow) → Session grow sig (Ret (core3 grow))}
    (reached : Machine.Config (core3 grow) (HostState sig)) (destination : RecordDestination)
    (inst : InstId) (area : Layout) (count pointer : Nat) (plan : List Object)
    (finish : Nat → Except Stored.Endpoints.RecordLower.Issue Unit → Session grow sig (Ret (core3 grow)))
    (resume : Ret (core3 grow) → Session grow sig (Ret (core3 grow)))
    (resumes : resume (.nat pointer) = (do
      let address ← validateListRange (destination.context inst) area count pointer
      let verdict ← (Stored.OwnedMemory.Claims.Record.authority recordClaims Limits.spec
        (destination.context inst)).prepare plan
      finish address verdict))
    {thread segments rest}
    (returned : reached.ctl = ⟨thread, .prog (.pure (.nat pointer)), .prog resume :: segments⟩ :: rest)
    (aligned : pointer = alignTo pointer area.alignment) {bytes : Nat}
    (sized : (core3 grow).memSize? reached.core destination.memory = some bytes)
    (bounds : pointer + count * area.size ≤ bytes) :
    ∃ labels, (∀ label ∈ labels, label = .tau) ∧
      RangeReturnTrails profile ready dispatch reached labels
        { reached with ctl := ⟨thread, .prog (finish pointer
          (Stored.OwnedMemory.Claims.Record.prepare reached.store reached.host.writer plan)),
          segments⟩ :: rest } := by
  let recheck := fun address => do
    let verdict ← (Stored.OwnedMemory.Claims.Record.authority recordClaims Limits.spec
      (destination.context inst)).prepare plan
    finish address verdict
  have checked := list_range_body destination inst area count pointer ((core3 grow).view reached.core)
    reached.store reached.host thread
  have unaligned : ¬ pointer ≠ alignTo pointer area.alignment := fun different => different aligned
  simp only [unaligned, ite_false, CoreEngine.view, sized, bounds, ite_true] at checked
  have valid : (Plain.runBody (validateListRange (destination.context inst) area count pointer)
      ((core3 grow).view reached.core) reached.store reached.host (some thread)).2.2 = .ok pointer :=
    congrArg (fun result => result.2.2) checked
  have resumed := list_range_resume (profile := profile) (ready := ready) (dispatch := dispatch)
    destination inst area count pointer recheck resume resumes returned
  dsimp only at resumed
  rw [valid] at resumed
  obtain ⟨labels, silent, tracks⟩ := resumed
  have reads : ∀ place, Prefix profile ready dispatch
      { reached with ctl := ⟨thread, .prog (recheck pointer), segments⟩ :: rest } place [.tau, .tau]
      { reached with ctl := ⟨thread, .prog (finish pointer
        (Stored.OwnedMemory.Claims.Record.prepare reached.store reached.host.writer plan)),
        segments⟩ :: rest } place :=
    fun _ => .step (.get rfl) rfl (.step (.hostGet rfl) rfl (.done _ _))
  refine ⟨labels ++ [.tau, .tau], ?_, ?_⟩
  · intro label member
    rcases List.mem_append.mp member with inPrefix | inReads
    · exact silent label inPrefix
    · simpa using inReads
  · exact fun mark => (tracks mark).append (keepsOccurrence reads _)

theorem range_return_retains (tracks : RangeReturnTrails profile ready dispatch before trace after) :
    RetainsBelowTop profile ready dispatch before trace after := by
  intro depth
  obtain ⟨place, same, run⟩ := (tracks (some (.active 0 (depth + 1)))).survives
  cases same
  exact run

theorem list_range_resume_retains (destination : RecordDestination) (inst : InstId) (area : Layout)
    (count pointer : Nat) (finish : Nat → P (core3 grow) Host (Ret (core3 grow)))
    (resume : Ret (core3 grow) → P (core3 grow) Host (Ret (core3 grow)))
    (resumes : resume (.nat pointer) = (validateListRange (destination.context inst) area count pointer >>= finish))
    {thread segments rest}
    (returned : after.ctl = ⟨thread, .prog (.pure (.nat pointer)), .prog resume :: segments⟩ :: rest) :
    let body := validateListRange (destination.context inst) area count pointer
    match (Plain.runBody body ((core3 grow).view after.core) after.store after.host (some thread)).2.2 with
    | .ok value => ∃ labels, (∀ label ∈ labels, label = .tau) ∧
        RetainsBelowTop profile ready dispatch after labels
          { after with ctl := ⟨thread, .prog (finish value), segments⟩ :: rest }
    | .error (.trapped reason) => ∃ count, Machine.Steps profile ready dispatch after
        (List.replicate count .tau ++ [.trap reason]) (Machine.StepDefs.trapCfg after)
    | .error _ => False := by
  have run := list_range_resume (profile := profile) (ready := ready) (dispatch := dispatch)
    destination inst area count pointer finish resume resumes returned
  dsimp only at run ⊢
  generalize (Plain.runBody (validateListRange (destination.context inst) area count pointer)
    ((core3 grow).view after.core) after.store after.host (some thread)).2.2 = verdict at run ⊢
  cases verdict with
  | ok value =>
    obtain ⟨labels, silent, tracks⟩ := run
    exact ⟨labels, silent, range_return_retains tracks⟩
  | error issue =>
    cases issue with
    | trapped reason =>
      obtain ⟨count, tracks⟩ := run
      exact ⟨count, (tracks none).steps⟩
    | _ => exact run

theorem compiled_payload_start {sig : Stored.Signature} {ready : HostReady (HostState sig)}
    {dispatch : Call (core3 grow) → Session grow sig (Ret (core3 grow))}
    (reached : Machine.Config (core3 grow) (HostState sig)) (destination : RecordDestination) (inst : InstId)
    (type : Stored.TypeOf) (payload : Stored.OwnedMemory.Payload type) (output : Stored.Lower.Output)
    (field : Field) (plan : List Object)
    (finish : Except Stored.Endpoints.RecordLower.Issue output.Result → Session grow sig (Ret (core3 grow)))
    (compiled : Stored.OwnedMemory.Claims.Record.preflightValue (destination.context (grow := grow) inst) type
      payload output = .ok (field, plan))
    (destinationChecked : destination.check ((core3 grow).view reached.core) = .ok ()) {thread segments rest}
    (focused : reached.ctl = ⟨thread, .prog (Stored.OwnedMemory.Claims.Record.lowerValue recordClaims
      Limits.spec Quirks.none (destination.context inst) type payload output >>= finish), segments⟩ :: rest) :
    let cx := destination.context (grow := grow) inst
    let authority := Stored.OwnedMemory.Claims.Record.authority recordClaims Limits.spec cx
    field.value = payload.val.value ∧ field.LayoutMatches type ∧
    payload.val.owners = field.objects.filterMap Object.ownerReceipt ∧
    (∃ next : Except Stored.Endpoints.RecordLower.Issue Unit → Session grow sig (Ret (core3 grow)),
      reached.ctl = ⟨thread, .prog (.op .get (fun store => .op .hostGet fun current =>
        next (Stored.OwnedMemory.Claims.Record.prepare store current.writer field.objects))), segments⟩ :: rest ∧
      (∃ width, next (.ok ()) = .op .readCore width)) ∧
    match Stored.OwnedMemory.Claims.Record.prepare reached.store reached.host.writer field.objects with
    | .error issue => (∀ place, Prefix profile ready dispatch reached place [.tau, .tau]
        { reached with ctl := ⟨thread, .prog (finish (.error issue)), segments⟩ :: rest } place) ∧
      Plain.HostFramedSteps HostState.writer profile ready dispatch reached [.tau, .tau]
        { reached with ctl := ⟨thread, .prog (finish (.error issue)), segments⟩ :: rest }
    | .ok () => (∀ place, Prefix profile ready dispatch reached place [.tau, .tau, .tau]
        { reached with ctl := ⟨thread, .prog (
          if !Stored.Lower.fits Quirks.none destination.encoding destination.width type payload.val.value then
            finish (.error (.preflight (.abi .allocationPrecondition)))
          else Internal.emitValue Limits.spec Quirks.none cx authority destination.width type field output >>= finish),
          segments⟩ :: rest } place) ∧
      Plain.HostFramedSteps HostState.writer profile ready dispatch reached [.tau, .tau, .tau]
        { reached with ctl := ⟨thread, .prog (
          if !Stored.Lower.fits Quirks.none destination.encoding destination.width type payload.val.value then
            finish (.error (.preflight (.abi .allocationPrecondition)))
          else Internal.emitValue Limits.spec Quirks.none cx authority destination.width type field output >>= finish),
          segments⟩ :: rest } := by
  let cx := destination.context (grow := grow) inst
  let authority := Stored.OwnedMemory.Claims.Record.authority (recordClaims (sig := sig)) Limits.spec cx
  have planIsField : plan = field.objects := by
    have compiledField := compiled
    simp only [Stored.OwnedMemory.Claims.Record.preflightValue, bind, Except.bind, Except.mapError] at compiledField
    split at compiledField <;> first | contradiction | exact compileValue_plan _ _ _ _ _ _ _ compiledField
  have owners := Stored.OwnedMemory.Claims.Record.preflightValue_receipts _ _ _ _ _ _ compiled
  rw [planIsField] at owners
  refine ⟨Stored.OwnedMemory.Claims.Record.preflightValue_value _ _ _ _ _ _ compiled,
    Stored.OwnedMemory.Claims.Record.preflightValue_layout _ _ _ _ _ _ compiled, owners, ?_⟩
  let proceed : AddrType → Session grow sig (Except Stored.Endpoints.RecordLower.Issue output.Result) := fun width =>
    if !Stored.Lower.fits Quirks.none cx.opts.encoding width type payload.val.value then
      pure (.error (.preflight (.abi .allocationPrecondition)))
    else Internal.emitValue Limits.spec Quirks.none cx authority width type field output
  let next : Except Stored.Endpoints.RecordLower.Issue Unit → Session grow sig (Ret (core3 grow)) := fun verdict =>
    (match verdict with
    | .error issue => pure (.error issue)
    | .ok () => ptrType cx >>= proceed) >>= finish
  simp only [Stored.OwnedMemory.Claims.Record.lowerValue, Internal.lowerWithPlan, compiled] at focused
  have read : reached.ctl = ⟨thread, .prog (.op .get (fun store => .op .hostGet fun current =>
      next (Stored.OwnedMemory.Claims.Record.prepare store current.writer field.objects))), segments⟩ :: rest := focused
  have readWidthFocus : next (.ok ()) = .op .readCore (fun view => proceed (ptrTypeIn view cx) >>= finish) := by
    simp only [next, bind_assoc]
    rfl
  refine ⟨⟨next, read, _, readWidthFocus⟩, ?_⟩
  let middle := { reached with ctl := ⟨thread, .prog (next
    (Stored.OwnedMemory.Claims.Record.prepare reached.store reached.host.writer field.objects)), segments⟩ :: rest }
  have reads (place : Location) : Prefix profile ready dispatch reached place [.tau, .tau] middle place :=
    .step (middle := place) (.get read) (by rw [transitionEdit, read]; cases place <;> rfl)
      (.step (middle := place) (.hostGet rfl) (by cases place <;> rfl) (.done _ _))
  have frames : Plain.HostFramedSteps HostState.writer profile ready dispatch reached [.tau, .tau] middle :=
    .next (.get read) rfl (.next (.hostGet rfl) rfl (.done _))
  cases verdict : Stored.OwnedMemory.Claims.Record.prepare reached.store reached.host.writer field.objects with
  | error issue =>
    simp only [middle, verdict] at reads frames
    exact ⟨reads, frames⟩
  | ok answer =>
    cases answer
    have width : ptrTypeIn ((core3 grow).view reached.core) cx = destination.width := by
      simp [ptrTypeIn, CanonOpts.ptrType, CoreEngine.view, cx, RecordDestination.context, check_width _ _ destinationChecked]
    have readWidth : middle.ctl = ⟨thread, .prog (.op .readCore (fun view =>
      proceed (ptrTypeIn view cx) >>= finish)), segments⟩ :: rest := by
      simp only [middle, verdict, readWidthFocus]
    let nextCfg := { reached with ctl :=
      ⟨thread, .prog (proceed (ptrTypeIn ((core3 grow).view reached.core) cx) >>= finish), segments⟩ :: rest }
    have step (place : Location) : Prefix profile ready dispatch middle place [.tau] nextCfg place :=
      .step (.readCore readWidth) (by rw [transitionEdit, readWidth]; cases place <;> rfl) (.done _ _)
    have framed : Plain.HostFramedSteps HostState.writer profile ready dispatch middle [.tau]
      nextCfg := .next (.readCore readWidth) rfl (.done _)
    dsimp only [nextCfg] at step framed
    rw [width] at step framed
    have tail := fun place => (reads place).append (step place)
    have finished := frames.append framed
    by_cases fits : Stored.Lower.fits Quirks.none destination.encoding destination.width type payload.val.value = true
    · simp [proceed, cx, authority, RecordDestination.context, fits] at tail finished ⊢
      exact ⟨tail, finished⟩
    · have fails := Bool.eq_false_iff.mpr fits
      simpa [proceed, cx, RecordDestination.context, fails] using And.intro tail finished

end Silmaril.Proofs.Wasm.Game.HandleAccept.Wit.OwnedMemory.Claims.PayloadCursor
