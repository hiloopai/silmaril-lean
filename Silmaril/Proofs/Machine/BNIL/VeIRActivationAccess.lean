module

public import Silmaril.Proofs.Machine.BNIL.VeIRActivationLowering
import all Silmaril.Proofs.Machine.BNIL.VeIRActivation
import all Silmaril.Proofs.Machine.BNIL.VeIRActivationLowering
import all Silmaril.Proofs.Machine.BNIL.VeIRSource
import all Silmaril.Proofs.Machine.BNIL.VeIRExpr
import all Silmaril.Proofs.Machine.BNIL.VeIRBuilder

public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

/-- The argument tuple shared by a lowered memory statement and the access
    runtime. The architectural address and data remain i64 words. -/
@[expose] def accessArguments : List Ref :=
  [VeIR.intRef "%address", VeIR.intRef "%data", VeIR.intRef "%width", VeIR.intRef "%little",
    VeIR.intRef "%op", VeIR.intRef "%resume"]

@[expose] def accessLabel (s : VeIR.Output) : String := s!"resume{s.nextName}"

/-- Reserve the resume index before emitting the branch to `access`. -/
@[expose] def reserveAccess (s : VeIR.Output) : VeIR.Output :=
  { s with nextName := s.nextName + 1, resumes := s.resumes.push (accessLabel s) }

theorem reserveAccess_extends (s : VeIR.Output) : OutputExtends s (reserveAccess s) := by
  refine ⟨fun _ b h => ⟨b, h, DraftExtends.refl _⟩, ⟨[], by simp [reserveAccess]⟩,
    ⟨[accessLabel s], by simp [reserveAccess]⟩, Nat.le_succ _, Nat.le_refl _⟩

/-- Invert the actual shared-memory emitter. The continuation code remains
    inside the source statement, while the runtime sees only its arguments
    and the continuation's index. -/
theorem veir_emitMemory_emitted (s t : VeIR.Output) (dst : Option Nat) (width : Nat) (endian : Endian)
    (address data : Ref) (built : (VeIR.emitMemory dst width endian address data).run s = .ok ((), t)) :
    ∃ (size little op resume : Ref) (s1 s2 s3 beforeEdge closed entered : VeIR.Output),
      (VeIR.lit width).run (reserveAccess s) = .ok (size, s1) ∧
      (VeIR.lit (if endian == .little then 1 else 0)).run s1 = .ok (little, s2) ∧
      (VeIR.lit (if dst.isSome then 0 else 1)).run s2 = .ok (op, s3) ∧
      (VeIR.lit s.resumes.size).run s3 = .ok (resume, beforeEdge) ∧
      (VeIR.branch "access" [address, data, size, little, op, resume]).run beforeEdge = .ok ((), closed) ∧
      (VeIR.begin (accessLabel s)).run closed = .ok ((), entered) ∧
      match dst with
      | none => t = entered
      | some slot => ∃ word loaded, (VeIR.readLocal VeIR.memoryResultSlot).run entered = .ok (word, loaded) ∧
          (VeIR.writeLocal slot word).run loaded = .ok ((), t) := by
  have unfoldAccess : (VeIR.emitMemory dst width endian address data).run s = ((VeIR.lit width >>= fun size =>
      VeIR.lit (if endian == .little then 1 else 0) >>= fun little =>
      VeIR.lit (if dst.isSome then 0 else 1) >>= fun op =>
      VeIR.lit s.resumes.size >>= fun resume =>
      VeIR.branch "access" [address, data, size, little, op, resume] >>= fun _ =>
      VeIR.begin (accessLabel s) >>= fun _ =>
      match dst with
      | none => pure ()
      | some slot => VeIR.readLocal VeIR.memoryResultSlot >>= VeIR.writeLocal slot).run (reserveAccess s)) := by
    cases dst <;> rfl
  rw [unfoldAccess] at built
  simp only [StateT.run_bind] at built
  obtain ⟨⟨size, s1⟩, sizeRun, rest⟩ := veir_except_bind_ok built
  obtain ⟨⟨little, s2⟩, littleRun, rest⟩ := veir_except_bind_ok rest
  obtain ⟨⟨op, s3⟩, opRun, rest⟩ := veir_except_bind_ok rest
  obtain ⟨⟨resume, beforeEdge⟩, resumeRun, rest⟩ := veir_except_bind_ok rest
  obtain ⟨⟨⟨⟩, closed⟩, edgeRun, rest⟩ := veir_except_bind_ok rest
  obtain ⟨⟨⟨⟩, entered⟩, beginRun, rest⟩ := veir_except_bind_ok rest
  refine ⟨size, little, op, resume, s1, s2, s3, beforeEdge, closed, entered,
    sizeRun, littleRun, opRun, resumeRun, edgeRun, beginRun, ?_⟩
  cases dst with
  | none => exact (Prod.mk.inj (Except.ok.inj rest)).2.symm
  | some slot =>
    change ((VeIR.readLocal VeIR.memoryResultSlot >>= VeIR.writeLocal slot).run entered) = .ok ((), t) at rest
    rw [StateT.run_bind] at rest
    obtain ⟨⟨word, loaded⟩, read, write⟩ := veir_except_bind_ok rest
    exact ⟨word, loaded, read, write⟩

/-- The concrete arguments passed to `access` at a lowered memory site. -/
structure AccessWords where
  address : UInt64
  data : UInt64
  width : UInt64
  little : UInt64
  op : UInt64
  resume : UInt64

@[expose] def AccessWords.toList (words : AccessWords) : List UInt64 :=
  [words.address, words.data, words.width, words.little, words.op, words.resume]

@[expose] def AccessWords.install (words : AccessWords) (s : VeIRCore.State) : VeIRCore.State :=
  {s with values := s.values
    |>.insert "%address" (.int w64 words.address)
    |>.insert "%data" (.int w64 words.data)
    |>.insert "%width" (.int w64 words.width)
    |>.insert "%little" (.int w64 words.little)
    |>.insert "%op" (.int w64 words.op)
    |>.insert "%resume" (.int w64 words.resume)}

/-- The memory runtime can read every incoming LLVM operand with its emitted
    type, including the continuation index. -/
theorem veir_access_arguments_live (words : AccessWords) (state : VeIRCore.State) :
    accessArguments.mapM ((words.install state).integer w64) = .ok words.toList := by
  have address : (words.install state).integer w64 (VeIR.intRef "%address") = .ok words.address := by
    apply veir_integer_of_value rfl
    simp only [AccessWords.install, VeIR.intRef, Std.HashMap.getElem?_insert]
    simp (config := {decide := true})
  have data : (words.install state).integer w64 (VeIR.intRef "%data") = .ok words.data := by
    apply veir_integer_of_value rfl
    simp only [AccessWords.install, VeIR.intRef, Std.HashMap.getElem?_insert]
    simp (config := {decide := true})
  have width : (words.install state).integer w64 (VeIR.intRef "%width") = .ok words.width := by
    apply veir_integer_of_value rfl
    simp only [AccessWords.install, VeIR.intRef, Std.HashMap.getElem?_insert]
    simp (config := {decide := true})
  have little : (words.install state).integer w64 (VeIR.intRef "%little") = .ok words.little := by
    apply veir_integer_of_value rfl
    simp only [AccessWords.install, VeIR.intRef, Std.HashMap.getElem?_insert]
    simp (config := {decide := true})
  have op : (words.install state).integer w64 (VeIR.intRef "%op") = .ok words.op := by
    apply veir_integer_of_value rfl
    simp only [AccessWords.install, VeIR.intRef, Std.HashMap.getElem?_insert]
    simp (config := {decide := true})
  have resume : (words.install state).integer w64 (VeIR.intRef "%resume") = .ok words.resume := by
    apply veir_integer_of_value rfl
    simp only [AccessWords.install, VeIR.intRef, Std.HashMap.getElem?_insert]
    simp (config := {decide := true})
  simp [accessArguments, AccessWords.toList, List.mapM_cons, address, data, width, little, op, resume,
    bind, Except.bind, pure, Except.pure]

private theorem typedArgs (s : VeIRCore.State) (args : List Ref) (words : List UInt64)
    (read : args.mapM (s.integer w64) = .ok words) : args.mapM s.lookup = .ok (words.map (.int w64 ·)) := by
  induction args generalizing words with
  | nil => cases Except.ok.inj read; rfl
  | cons a as ih =>
    rw [List.mapM_cons] at read
    obtain ⟨word, live, rest⟩ := veir_except_bind_ok read
    obtain ⟨tail, restRead, final⟩ := veir_except_bind_ok rest
    cases Except.ok.inj final
    rw [List.mapM_cons, lookup_of_integer live]
    change (as.mapM s.lookup >>= fun vs => pure (.int w64 word :: vs)) = _
    rw [ih _ restRead]
    rfl

/-- Enter `access` from the actual compiled branch. The only target values
    bound by this transfer are the six named runtime arguments. -/
theorem veir_access_branch_steps {setup body : VeIR.Output} {mod : VeIRModule} {blocks : Blocks}
    (assembly : BodyAssembly setup body mod blocks) (s t : VeIR.Output) (start : VeIRCore.Frame)
    (args : List Ref) (word : AccessWords) (access : VeIRCore.Block)
    (point : AtPoint blocks s start) (extension : OutputExtends t body)
    (built : (VeIR.branch "access" args).run s = .ok ((), t))
    (lookup : blocks["access"]? = some access) (signature : access.args = accessArguments)
    (reads : args.mapM (start.state.integer w64) = .ok word.toList) :
    ScopedSteps blocks mod.returnCount (fun name => name ∈ accessArguments.map (·.name))
      start 1 ⟨access, 0, word.install start.state⟩ := by
  obtain ⟨draft, found, active, index⟩ := point
  cases Except.ok.inj built
  let closed : VeIR.DraftBlock := {draft with term := some (.br ⟨"access", args⟩)}
  have hasTerm : (s.blocks.modify s.point fun b => {b with term := closed.term})[s.point]? = some closed := by
    simp [closed, Array.getElem?_modify, found]
  obtain ⟨lowered, resolved, _, _, blockEq⟩ := veir_finish_body_prefix _ setup body mod mod.returnCount s.point
    closed blocks assembly.header extension hasTerm assembly.assembly assembly.blockMap
  have compiled : start.block = ⟨draft.label, draft.args, draft.body, .br ⟨"access", args⟩⟩ :=
    (Option.some.inj (active.symm.trans resolved)).trans (blockEq _ rfl)
  have atEnd : start.block.body[start.index]? = none := by rw [compiled, index]; simp
  have term : start.block.term = .br ⟨"access", args⟩ := by rw [compiled]
  have transferArgs := typedArgs start.state args word.toList reads
  have transferred : transfer blocks start.state ⟨"access", args⟩ = .ok ⟨access, 0, word.install start.state⟩ := by
    simp [transfer, lookup, signature, transferArgs, accessArguments, AccessWords.toList, AccessWords.install,
      VeIR.intRef, bind, Except.bind, pure, Except.pure, Value.ty, List.forIn_cons]
  have moved : step blocks mod.returnCount start = .ok (.next ⟨access, 0, word.install start.state⟩) := by
    simp [step, atEnd, term, transferred, bind, Except.bind, pure, Except.pure]
  exact .next moved (by simp [stepDefinitions, atEnd, signature]) (.refl _)

/-- The statement-specific code after the runtime resumes. A store needs no
    further instructions. A load copies the reserved result word to its local. -/
@[expose] def AccessContinuation (dst : Option Nat) (entered out : VeIR.Output) : Prop :=
  match dst with
  | none => out = entered
  | some slot => ∃ word loaded, (VeIR.readLocal VeIR.memoryResultSlot).run entered = .ok (word, loaded) ∧
      (VeIR.writeLocal slot word).run loaded = .ok ((), out)

private theorem continuationExtends {dst : Option Nat} {entered out : VeIR.Output}
    (ready : OpenPoint entered) (h : AccessContinuation dst entered out) :
    OutputExtends entered out ∧ OpenPoint out := by
  cases dst with
  | none => cases h; exact ⟨OutputExtends.refl _, ready⟩
  | some slot =>
    obtain ⟨word, loaded, read, write⟩ := h
    obtain ⟨loadExt, loadOpen⟩ := openReadLocal VeIR.memoryResultSlot _ word loaded ready read
    obtain ⟨writeExt, writeOpen⟩ := openWriteLocal slot word _ _ _ loadOpen write
    exact ⟨loadExt.trans writeExt, writeOpen⟩

private theorem emitMemory_reserves (dst : Option Nat) (width : Nat) (endian : Endian) (address data : Ref)
    (before after : VeIR.Output) (ready : OpenPoint before)
    (built : (VeIR.emitMemory dst width endian address data).run before = .ok ((), after)) :
    OutputExtends (reserveAccess before) after ∧ OpenPoint after := by
  obtain ⟨size, little, op, resume, s1, s2, s3, edge, closed, entered,
    sizeRun, littleRun, opRun, resumeRun, edgeRun, beginRun, rest⟩ :=
    veir_emitMemory_emitted before after dst width endian address data built
  have opened : OpenPoint (reserveAccess before) := ready
  obtain ⟨sizeExt, sizeOpen⟩ := veir_constant_mono _ _ _ _ _ opened sizeRun
  obtain ⟨littleExt, littleOpen⟩ := veir_constant_mono _ _ _ _ _ sizeOpen littleRun
  obtain ⟨opExt, opOpen⟩ := veir_constant_mono _ _ _ _ _ littleOpen opRun
  obtain ⟨resumeExt, resumeOpen⟩ := veir_constant_mono _ _ _ _ _ opOpen resumeRun
  obtain ⟨edgeExt, _⟩ := veir_terminate_mono (.br ⟨"access", [address, data, size, little, op, resume]⟩)
    _ _ _ resumeOpen edgeRun
  obtain ⟨beginExt, entryOpen⟩ := veir_begin_mono (accessLabel before) [] _ _ _ trivial beginRun
  have continues : AccessContinuation dst entered after := by cases dst <;> exact rest
  obtain ⟨suffix, stillOpen⟩ := continuationExtends entryOpen continues
  exact ⟨sizeExt.trans (littleExt.trans (opExt.trans (resumeExt.trans (edgeExt.trans (beginExt.trans suffix))))), stillOpen⟩

/-- A memory site closes its current block and opens a fresh continuation.
    Resume indices and previous blocks remain stable as code is appended. -/
theorem veir_emitMemory_mono (dst : Option Nat) (width : Nat) (endian : Endian) (address data : Ref) :
    EmitMono OpenPoint (VeIR.emitMemory dst width endian address data) (fun _ => OpenPoint) := by
  intro before result after ready built
  cases result
  obtain ⟨extension, opened⟩ := emitMemory_reserves dst width endian address data before after ready built
  exact ⟨(reserveAccess_extends before).trans extension, opened⟩

private theorem litValue {setup : VeIR.Output} {blocks : Blocks} {s t : VeIR.Output} {frame : VeIRCore.Frame}
    {n : Nat} {r : Ref}
    (initialized : ConstantsLive setup frame.state) (point : AtPoint blocks s frame) (pool : ConstantsDeclared s)
    (included : t.constantDecls.toList <+: setup.constantDecls.toList)
    (run : (VeIR.lit n).run s = .ok (r, t)) :
    AtPoint blocks t frame ∧ ConstantsDeclared t ∧ frame.state.integer w64 r = .ok n.toUInt64 := by
  obtain ⟨reached, word⟩ := veir_constant_at_point blocks s t setup frame w64 n.toUInt64 r point pool included initialized run
  have eq : mask w64.bits n.toUInt64 = n.toUInt64 := veir_mask_small w64 _ (UInt64.toNat_lt _)
  exact ⟨reached, (veir_constant_declared _ _ _ _ _ pool run).1, eq ▸ word⟩

/-- Execute the source memory statement's emitted edge and identify its
    exact continuation in the final dispatch table. The shared runtime can
    now execute from `access` using the installed operands. -/
theorem veir_emitMemory_enter_steps {setup body : VeIR.Output} {mod : VeIRModule} {blocks : Blocks}
    (assembly : BodyAssembly setup body mod blocks) (s t : VeIR.Output) (start : VeIRCore.Frame)
    (dst : Option Nat) (width : Nat) (endian : Endian) (address data : Ref) (addr value : UInt64)
    (access : VeIRCore.Block)
    (point : AtPoint blocks s start) (opened : OpenPoint s) (extension : OutputExtends t body)
    (declared : ConstantsDeclared s) (prefixConstants : body.constantDecls.toList <+: setup.constantDecls.toList)
    (initialized : ConstantsLive setup start.state)
    (built : (VeIR.emitMemory dst width endian address data).run s = .ok ((), t))
    (mapped : blocks["access"]? = some access) (signature : access.args = accessArguments)
    (addrValue : start.state.integer w64 address = .ok addr) (dataValue : start.state.integer w64 data = .ok value) :
    let words : AccessWords := ⟨addr, value, width.toUInt64, (if endian == .little then 1 else 0),
      (if dst.isSome then 0 else 1), s.resumes.size.toUInt64⟩
    ∃ entered join,
      ScopedSteps blocks mod.returnCount (fun name => name ∈ accessArguments.map (·.name))
        start 1 ⟨access, 0, words.install start.state⟩ ∧
      body.resumes[s.resumes.size]? = some (accessLabel s) ∧
      blocks[accessLabel s]? = some join ∧ join.args = [] ∧
      (∀ resumed, AtPoint blocks entered ⟨join, 0, resumed⟩) ∧
      entered.localValues = {} ∧ ConstantsDeclared entered ∧ entered.firstLocalSlot = s.firstLocalSlot ∧
      OpenPoint entered ∧ OutputExtends entered body ∧ AccessContinuation dst entered t := by
  intro words
  obtain ⟨size, little, op, resume, s1, s2, s3, beforeEdge, closed, entered,
    sizeRun, littleRun, opRun, resumeRun, edgeRun, beginRun, afterRuntime⟩ :=
    veir_emitMemory_emitted s t dst width endian address data built
  have continuation : AccessContinuation dst entered t := by cases dst <;> exact afterRuntime
  have preparedOpen : OpenPoint (reserveAccess s) := opened
  obtain ⟨sizeExt, sizeOpen⟩ := veir_constant_mono _ _ _ _ _ preparedOpen sizeRun
  obtain ⟨littleExt, littleOpen⟩ := veir_constant_mono _ _ _ _ _ sizeOpen littleRun
  obtain ⟨opExt, opOpen⟩ := veir_constant_mono _ _ _ _ _ littleOpen opRun
  obtain ⟨resumeExt, resumeOpen⟩ := veir_constant_mono _ _ _ _ _ opOpen resumeRun
  obtain ⟨edgeExt, _⟩ := veir_terminate_mono (.br ⟨"access", [address, data, size, little, op, resume]⟩)
    _ _ _ resumeOpen edgeRun
  obtain ⟨beginExt, enteredOpen⟩ := veir_begin_mono (accessLabel s) [] _ _ _ trivial beginRun
  have continuationPrefix := (continuationExtends enteredOpen continuation).1.trans extension
  have closedPrefix := beginExt.trans continuationPrefix
  have edgePrefix := edgeExt.trans closedPrefix
  have resumePrefix := resumeExt.trans edgePrefix
  have opPrefix := opExt.trans resumePrefix
  have littlePrefix := littleExt.trans opPrefix
  have reservedPrefix := sizeExt.trans littlePrefix
  have here : AtPoint blocks (reserveAccess s) start := point
  obtain ⟨at1, pool1, sizeValue⟩ := litValue initialized here declared
    (littlePrefix.constants.trans prefixConstants) sizeRun
  obtain ⟨at2, pool2, littleValue⟩ := litValue initialized at1 pool1
    (opPrefix.constants.trans prefixConstants) littleRun
  obtain ⟨at3, pool3, opValue⟩ := litValue initialized at2 pool2
    (resumePrefix.constants.trans prefixConstants) opRun
  obtain ⟨atEdge, poolEdge, resumeValue⟩ := litValue initialized at3 pool3
    (edgePrefix.constants.trans prefixConstants) resumeRun
  have record : body.resumes[s.resumes.size]? = some (accessLabel s) := by
    obtain ⟨tail, listEq⟩ := reservedPrefix.resumes
    have inside : s.resumes.size < (reserveAccess s).resumes.toList.length := by simp [reserveAccess]
    rw [← Array.getElem?_toList, ← listEq, List.getElem?_append_left inside, Array.getElem?_toList]
    exact Array.getElem?_push_size
  have reads : [address, data, size, little, op, resume].mapM (start.state.integer w64) = .ok words.toList := by
    simp only [List.mapM_cons, addrValue, dataValue, sizeValue, littleValue, opValue, resumeValue, bind, Except.bind,
      pure, Except.pure, List.mapM_nil]
    cases endian <;> cases dst <;> rfl
  have enteredAccess := veir_access_branch_steps assembly beforeEdge closed start _ words access atEdge closedPrefix
    edgeRun mapped signature reads
  obtain ⟨join, found, noArgs, empty, joinPoint⟩ := veir_begin_in_map assembly closed entered (accessLabel s) []
    beginRun continuationPrefix
  have afterConst := ((constant_metadata resumeRun).2.1.trans ((constant_metadata opRun).2.1.trans
      ((constant_metadata littleRun).2.1.trans (constant_metadata sizeRun).2.1)))
  have closedData := metaTerm (.br ⟨"access", [address, data, size, little, op, resume]⟩) _ _ _ edgeRun
  have enteredData := metaBegin (accessLabel s) [] _ _ _ beginRun
  exact ⟨entered, join, enteredAccess, record, found, noArgs, joinPoint, empty, enteredData.2 (closedData.2 poolEdge),
    enteredData.1.trans (closedData.1.trans afterConst), enteredOpen, continuationPrefix, continuation⟩

private theorem reservedRead {s t : VeIR.Output} {arg : Ref}
    (empty : s.localValues = {}) (reserved : VeIR.memoryResultSlot < s.firstLocalSlot)
    (built : (VeIR.readLocal VeIR.memoryResultSlot).run s = .ok (arg, t)) :
    ∃ loaded, (VeIR.load (VeIR.ptrRef s!"%slot{VeIR.memoryResultSlot}")).run s = .ok (arg, loaded) ∧
      t = {loaded with localValues := loaded.localValues.insert VeIR.memoryResultSlot arg} := by
  unfold VeIR.readLocal at built
  rw [StateT.run_bind, StateT.run_get] at built
  have missing : s.localValues[VeIR.memoryResultSlot]? = none := by simp [empty]
  simp only [pure_bind, missing] at built
  rw [StateT.run_bind, StateT.run_get] at built
  have below : ¬s.firstLocalSlot ≤ VeIR.memoryResultSlot := Nat.not_le_of_gt reserved
  simp only [pure_bind, ge_iff_le, below, ite_false, StateT.run_bind] at built
  obtain ⟨⟨value, loaded⟩, read, rest⟩ := veir_except_bind_ok built
  cases Except.ok.inj rest
  exact ⟨loaded, read, rfl⟩

/-- The continuation of a load reads the reserved word written by the
    runtime, then copies the value and sets the destination's init flag.
    All other slot and buffer cells survive. -/
theorem veir_access_load_resume_steps {setup body : VeIR.Output} {mod : VeIRModule} {blocks : Blocks}
    (assembly : BodyAssembly setup body mod blocks) (entered t : VeIR.Output) (start : VeIRCore.Frame)
    (layout : MemoryLayout) (slots first capacity base dst : Nat) (vars : Array (Option UInt64)) (word : UInt64)
    (ready : ExprFrameReady blocks setup layout slots first capacity base vars entered start)
    (extension : OutputExtends t body) (prefixConstants : t.constantDecls.toList <+: setup.constantDecls.toList)
    (continuation : AccessContinuation (some (base + dst)) entered t) (empty : entered.localValues = {})
    (reserved : VeIR.memoryResultSlot < first) (slice : first ≤ base) (fits : base + vars.size ≤ slots)
    (bounded : dst < vars.size)
    (fixedKind : ∀ name, RuntimeName setup layout slots first name → name.toList[1]? ≠ some 'v')
    (payload : backingCell start.state .arena VeIR.memoryResultSlot = some word) :
    ∃ fuel after, Steps blocks mod.returnCount start fuel after ∧
      ExprFrameReady blocks setup layout slots first capacity base (vars.set! dst (some word)) t after ∧
      ∃ loaded : VeIRCore.State, loaded.memory = start.state.memory ∧
        WriteLocalMatches first (base + dst) word loaded after.state := by
  obtain ⟨arg, cached, read, write⟩ := continuation
  obtain ⟨loaded, loadedRun, cachedEq⟩ := reservedRead empty (ready.firstSlot ▸ reserved) read
  have opRun : (VeIR.inst (.load .i64 (VeIR.ptrRef s!"%slot{VeIR.memoryResultSlot}"))).run entered = .ok (arg, loaded) := loadedRun
  obtain ⟨_, cachedOpen⟩ := openReadLocal VeIR.memoryResultSlot entered arg cached ready.openBlock read
  obtain ⟨writeExt, afterOpen⟩ := openWriteLocal (base + dst) arg _ _ _ cachedOpen write
  have fromLoaded : OutputExtends loaded cached := by
    cases cachedEq
    exact ⟨fun _ b h => ⟨b, h, DraftExtends.refl _⟩, ⟨[], by simp⟩, ⟨[], by simp⟩,
      Nat.le_refl _, Nat.le_refl _⟩
  obtain ⟨allocation, found, elem, size, _⟩ := ready.fixed.arena
  have reservedBound : VeIR.memoryResultSlot < slots := by omega
  have pointer : start.state.pointer (VeIR.ptrRef s!"%slot{VeIR.memoryResultSlot}") =
      .ok ⟨.arena, VeIR.memoryResultSlot⟩ := veir_pointer_of_value (ready.fixed.slotPtrs _ reservedBound)
  have value : evalOp start.state (.load .i64 (VeIR.ptrRef s!"%slot{VeIR.memoryResultSlot}")) = .ok (.int w64 word, start.state) := by
    simpa only [Element.width, payload] using veir_load_backingCell start.state _ .i64 .arena VeIR.memoryResultSlot
      allocation pointer found elem (size ▸ reservedBound)
  obtain ⟨afterLoad, ran, atLoad, sameMemory, bound, typed⟩ := veir_inst_steps assembly entered loaded start _ arg _
    ready.point (fromLoaded.trans (writeExt.trans extension)) opRun value
  have tag : arg.name.toList[1]? = some 'v' := by
    rw [(inst_stamp opRun).1]
    exact stamped_kind "%v" 'v' (by decide) entered.nextName
  have keepFixed (name : String) (needed : RuntimeName setup layout slots first name) : ¬name = arg.name :=
    fun equal => fixedKind name needed (equal.symm ▸ tag)
  have afterFixed := ready.fixed.ofScopedSteps sameMemory ran keepFixed
  have liveWord : afterLoad.state.integer w64 arg = .ok word := veir_integer_of_value typed bound
  have nextPool := (metaRead VeIR.memoryResultSlot entered arg cached read).2 ready.pool
  have nextFirst := (metaRead VeIR.memoryResultSlot entered arg cached read).1.trans ready.firstSlot
  have atCache : AtPoint blocks cached afterLoad := by cases cachedEq; exact atLoad
  have cacheEq : cached.localValues = ({} : Std.HashMap Nat Ref).insert VeIR.memoryResultSlot arg := by
    rw [cachedEq]
    rw [veir_inst] at opRun
    cases Except.ok.inj opRun
    simp [empty]
  have cacheMatch : CacheMatches cached afterLoad.state base vars := by
    intro j val ref _ hit
    have different : ¬VeIR.memoryResultSlot = base + j := by omega
    simp [cacheEq, different] at hit
  obtain ⟨_, after, wrote, reached, stillFixed, locals, cache, changed⟩ := veir_assignment_suffix_steps
    assembly cached t afterLoad layout slots first capacity base dst vars arg word atCache extension nextPool
    prefixConstants nextFirst slice fits bounded afterFixed (ready.locals.ofMemoryEq sameMemory) cacheMatch liveWord write
  obtain ⟨_, _, _, afterMeta⟩ := appendWriteLocal cached t (base + dst) arg (by rw [nextFirst]; omega) nextPool write
  have older : ExprNameBefore arg.name t.nextName := by
    obtain ⟨name, stamp⟩ := inst_stamp opRun
    have fresh : BeforeInst arg.name loaded.nextName := by
      rw [name, stamp]
      exact BeforeInst.fresh _
    exact (ExprNameBefore.ofInst fresh tag).mono (fromLoaded.trans writeExt).nextName
  have updated := veir_writeLocal_cache cached t (base + dst) arg write
  have cacheOlder (i : Nat) (ref : Ref) (hit : t.localValues[i]? = some ref) : ExprNameBefore ref.name t.nextName := by
    rw [updated, cacheEq, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert] at hit
    split at hit
    · exact (Option.some.inj hit) ▸ older
    · split at hit
      · exact (Option.some.inj hit) ▸ older
      · simp at hit
  exact ⟨_, after, ran.steps.trans wrote,
    ⟨reached, afterOpen, afterMeta.declared nextPool, afterMeta.firstLocalSlot.trans nextFirst, stillFixed, locals, cache, cacheOlder⟩,
    afterLoad.state, sameMemory, changed⟩

/-- Operands after expression evaluation. The presence of a payload
    distinguishes a store from a load. Store payloads are already masked to
    the byte width by `emitStore`. -/
structure AccessRequest where
  address : UInt64
  width : Nat
  endian : Endian
  payload : Option UInt64

@[expose] def AccessRequest.words (request : AccessRequest) (resume : Nat) : AccessWords :=
  ⟨request.address, request.payload.getD 0, request.width.toUInt64,
    (if request.endian == .little then 1 else 0), (if request.payload.isSome then 1 else 0), resume.toUInt64⟩

/-- Only the completed source access appends an event. An invalid access or
    an unwritten-byte read returns the source error before the append. -/
@[expose] def AccessRequest.effect (request : AccessRequest) (layout : MemoryLayout) (tag : UInt64)
    (src : Silmaril.Machine.BNIL.State) : Except String (UInt64 × Silmaril.Machine.BNIL.State) := do
  checkAccess layout request.address request.width
  match request.payload with
  | none =>
    let word ← loadBytes src.memory request.address request.width request.endian
    return (word, {src with trace := src.trace.push ⟨tag, .load, request.address, request.width, word⟩})
  | some word =>
    return (word, ⟨storeBytes src.memory request.address request.width request.endian word,
      src.trace.push ⟨tag, .store, request.address, request.width, word⟩⟩)

theorem AccessRequest.effect_event {request : AccessRequest} {layout : MemoryLayout} {tag : UInt64}
    {src next : Silmaril.Machine.BNIL.State} {word : UInt64} {event : MemEvent}
    (ran : request.effect layout tag src = .ok (word, next)) (appended : next.trace = src.trace.push event) :
    event.tag = tag ∧ event.width = request.width := by
  unfold AccessRequest.effect at ran
  simp only [bind, Except.bind, pure, Except.pure] at ran
  cases check : checkAccess layout request.address request.width with
  | error _ => simp [check] at ran
  | ok _ =>
    rw [check] at ran
    cases payload : request.payload with
    | none =>
      simp only [payload] at ran
      cases read : loadBytes src.memory request.address request.width request.endian with
      | error _ => simp [read] at ran
      | ok loaded =>
        rw [read] at ran
        have state := (Prod.mk.inj (Except.ok.inj ran)).2
        rw [← state] at appended
        have same := congrArg (fun tr : Array MemEvent => tr[src.trace.size]?) appended
        simp only [Array.getElem?_push_size, Option.some.injEq] at same
        rw [← same]
        exact ⟨rfl, rfl⟩
    | some value =>
      simp only [payload] at ran
      have state := (Prod.mk.inj (Except.ok.inj ran)).2
      rw [← state] at appended
      have same := congrArg (fun tr : Array MemEvent => tr[src.trace.size]?) appended
      simp only [Array.getElem?_push_size, Option.some.injEq] at same
      rw [← same]
      exact ⟨rfl, rfl⟩

/-- Agreement at a source instruction boundary, including the invocation
    index stored in the arena and attached to each encoded event. -/
structure AccessMatches (calls : List Invocation) (layout : MemoryLayout) (capacity invocation : Nat)
    (src : Silmaril.Machine.BNIL.State) (st : VeIRCore.State) : Prop where
  memory : ActivationMemory layout src.memory st
  trace : ∃ events, events.map Prod.snd = src.trace ∧ ActivationTrace capacity events st ∧ IndexedTraceTags calls events
  invocationSlot : backingCell st .arena VeIR.invocationSlot = some invocation.toUInt64

private theorem AccessMatches.ofMemoryEq {calls : List Invocation} {layout : MemoryLayout} {capacity invocation : Nat}
    {src : Silmaril.Machine.BNIL.State} {before after : VeIRCore.State}
    (matching : AccessMatches calls layout capacity invocation src before) (same : after.memory = before.memory) :
    AccessMatches calls layout capacity invocation src after := by
  have cell (buf : Buffer) (i : Nat) : backingCell after buf i = backingCell before buf i := by
    simp only [backingCell, same]
  obtain ⟨events, sourceTrace, ⟨bounded, count, trace⟩, tags⟩ := matching.trace
  refine ⟨?_, ⟨events, sourceTrace, ⟨bounded, (cell _ _).trans count, ?_⟩, tags⟩,
    (cell _ _).trans matching.invocationSlot⟩
  · intro i region found off valid
    simpa only [cell] using matching.memory i region found off valid
  · intro k index ev found
    simpa only [cell] using trace k index ev found

/-- On resuming after a successful access, only the trace count and the
    dedicated result slot may change in the slot arena. -/
structure AccessSlotFrame (before after : VeIRCore.State) : Prop where
  arena : ∀ i, i ≠ VeIR.traceCountSlot → i ≠ VeIR.memoryResultSlot →
    backingCell after .arena i = backingCell before .arena i
  localInit : ∀ i, backingCell after .localInit i = backingCell before .localInit i

private theorem AccessSlotFrame.locals {before after : VeIRCore.State} {base : Nat}
    {vars : Array (Option UInt64)} (matching : LocalsMatch before base vars)
    (afterRuntime : AccessSlotFrame before after) (ordinary : VeIR.traceCountSlot < base ∧ VeIR.memoryResultSlot < base) :
    LocalsMatch after base vars := by
  intro i value found
  obtain ⟨flag, word⟩ := matching i value found
  exact ⟨(afterRuntime.localInit _).trans flag,
    fun w h => (afterRuntime.arena _ (by omega) (by omega)).trans (word w h)⟩

/-- Runtime code is shared by all compiled statements. These two hypotheses
    specify its exact entry arguments, its indexed continuation, and the
    only changes to memory, trace, and arena cells. -/
structure AccessRuntime (blocks : Blocks) (setup : VeIR.Output) (layout : MemoryLayout)
    (returns slots first capacity : Nat) (resumes : Array String) (access : VeIRCore.Block) : Prop where
  mapped : blocks["access"]? = some access
  signature : access.args = accessArguments
  access_ok : ∀ (calls : List Invocation) (request : AccessRequest) resume label join invocation tag src next (before : VeIRCore.State) word
    (history : Array (Nat × MemEvent)),
    0 < request.width → request.width ≤ 8 →
    resumes[resume]? = some label → blocks[label]? = some join → join.args = [] →
    ActivationFixed setup layout slots first capacity before → AccessMatches calls layout capacity invocation src before →
    history.map Prod.snd = src.trace → ActivationTrace capacity history before →
    request.effect layout tag src = .ok (word, next) → next.trace.size ≤ capacity →
    ∃ fuel after, Steps blocks returns ⟨access, 0, (request.words resume).install before⟩ fuel ⟨join, 0, after⟩ ∧
      ActivationFixed setup layout slots first capacity after ∧ ActivationMemory layout next.memory after ∧
      backingCell after .arena VeIR.invocationSlot = some invocation.toUInt64 ∧
      (∃ event, next.trace = src.trace.push event ∧ ActivationTrace capacity (history.push (invocation, event)) after) ∧
      AccessSlotFrame before after ∧ backingCell after .arena VeIR.memoryResultSlot = some word
  access_trap : ∀ (calls : List Invocation) (request : AccessRequest) resume label join invocation tag src (before : VeIRCore.State),
    0 < request.width → request.width ≤ 8 →
    resumes[resume]? = some label → blocks[label]? = some join → join.args = [] →
    ActivationFixed setup layout slots first capacity before → AccessMatches calls layout capacity invocation src before →
    (match request.effect layout tag src with
     | .error _ => True
     | .ok (_, next) => capacity < next.trace.size) →
    ∃ fuel after, Steps blocks returns ⟨access, 0, (request.words resume).install before⟩ fuel after ∧ ActivationTrap blocks setup layout slots first capacity after

/-- The compiler emits the access block only when some instruction reserves
    a continuation. Memory-free modules have no access contract to supply. -/
@[expose] def AccessRuntimeAvailable (blocks : Blocks) (setup : VeIR.Output) (layout : MemoryLayout)
    (returns slots first capacity : Nat) (resumes : Array String) : Prop :=
  0 < resumes.size → ∃ access, AccessRuntime blocks setup layout returns slots first capacity resumes access

private theorem AccessMatches.afterWrite {calls : List Invocation} {layout : MemoryLayout} {capacity invocation first slot : Nat}
    {word : UInt64} {src : Silmaril.Machine.BNIL.State} {before after : VeIRCore.State}
    (matching : AccessMatches calls layout capacity invocation src before)
    (changed : WriteLocalMatches first slot word before after) (ordinary : VeIR.traceCountSlot < slot)
    (aboveInvocation : VeIR.invocationSlot < slot) : AccessMatches calls layout capacity invocation src after := by
  have buffers (b : Buffer) (i : Nat) (arena : b ≠ .arena) (init : b ≠ .localInit) :
      backingCell after b i = backingCell before b i := by simp only [backingCell, changed.foreign b arena init]
  obtain ⟨events, same, ⟨bounded, count, trace⟩, tags⟩ := matching.trace
  refine ⟨?_, ⟨events, same, ⟨bounded, ?_, ?_⟩, tags⟩, ?_⟩
  · intro i region found off bound
    have flags := buffers .byteInit ((layout.regions.take i).foldl (fun n r => n + r.size) 0 + off)
      (by decide) (by decide)
    have bytes := buffers (.region i) off (by intro h; cases h) (by intro h; cases h)
    simpa only [flags, bytes] using matching.memory i region found off bound
  · rw [changed.wordCells, ite_eq_right (Nat.ne_of_lt ordinary)]
    exact count
  · intro k index ev found
    simpa only [buffers .trace _ (by decide) (by decide)] using trace k index ev found
  · rw [changed.wordCells, ite_eq_right (Nat.ne_of_lt aboveInvocation)]
    exact matching.invocationSlot

/-- The footprint includes the runtime's two reserved arena cells and,
    for loads, the single source-local destination. -/
structure AccessStatementFrame (slot : Option Nat) (before after : VeIRCore.State) : Prop where
  arena : ∀ i, i ≠ VeIR.traceCountSlot → i ≠ VeIR.memoryResultSlot → slot ≠ some i →
    backingCell after .arena i = backingCell before .arena i
  localInit : ∀ i, slot ≠ some i → backingCell after .localInit i = backingCell before .localInit i

/-- The projection simulates the access suffix of a load or store from its
    evaluated operand refs, using only the shared runtime's two contracts.
    Failed or overflowing accesses reach the trap before the continuation. -/
theorem veir_memory_suffix_steps {calls : List Invocation} {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    {layout : MemoryLayout} {slots first capacity base invocation : Nat} {trap : VeIRCore.Block}
    {vars : Array (Option UInt64)} {s t : VeIR.Output} {start : VeIRCore.Frame}
    (env : ExprEnvironment blocks setup body mod layout slots first capacity trap)
    (runtime : AccessRuntimeAvailable blocks setup layout mod.returnCount slots first capacity body.resumes)
    (ready : ExprFrameReady blocks setup layout slots first capacity base vars s start)
    (slice : first ≤ base) (fits : base + vars.size ≤ slots) (reserved : VeIR.memoryResultSlot < first)
    (dst : Option Nat) (bound : ∀ i, dst = some i → i < vars.size) (request : AccessRequest)
    (kind : request.payload.isSome = !dst.isSome) (widthPos : 0 < request.width) (widthMax : request.width ≤ 8)
    (address payload : Ref) (addressValue : start.state.integer w64 address = .ok request.address)
    (dataValue : start.state.integer w64 payload = .ok (request.payload.getD 0))
    (tag : UInt64) (tagAt : InvocationTag calls invocation tag)
    (src : Silmaril.Machine.BNIL.State) (agreement : AccessMatches calls layout capacity invocation src start.state)
    (built : (VeIR.emitMemory (dst.map (base + ·)) request.width request.endian address payload).run s = .ok ((), t))
    (extension : OutputExtends t body) :
    ∃ fuel out, Steps blocks mod.returnCount start fuel out ∧
      match request.effect layout tag src with
      | .error _ => ActivationTrap blocks setup layout slots first capacity out
      | .ok (word, next) => if next.trace.size ≤ capacity then
          ExprFrameReady blocks setup layout slots first capacity base
            (dst.elim vars (fun i => vars.set! i (some word))) t out ∧
          AccessMatches calls layout capacity invocation next out.state ∧
          AccessStatementFrame (dst.map (base + ·)) start.state out.state
        else ActivationTrap blocks setup layout slots first capacity out := by
  have allocated := (emitMemory_reserves _ _ _ _ _ s t ready.openBlock built).1.trans extension
  have notEmpty : 0 < body.resumes.size := by
    obtain ⟨tail, eq⟩ := allocated.resumes
    have sizes := congrArg List.length eq
    simp only [List.length_append, Array.length_toList, reserveAccess, Array.size_push] at sizes
    omega
  obtain ⟨access, runtime⟩ := runtime notEmpty
  obtain ⟨entered, join, ran, resume, mapped, args, atJoin, empty, pool, firstSlot, opened, _, continuation⟩ :=
    veir_emitMemory_enter_steps env.assembly s t start (dst.map (base + ·)) request.width request.endian
      address payload request.address (request.payload.getD 0) access ready.point ready.openBlock extension ready.pool
      env.constantPrefix ready.fixed.constants built runtime.mapped runtime.signature addressValue dataValue
  have enter : Steps blocks mod.returnCount start 1 ⟨access, 0, (request.words s.resumes.size).install start.state⟩ := by
    have which : (if (dst.map (base + ·)).isSome then (0 : UInt64) else 1) =
        if request.payload.isSome then 1 else 0 := by
      cases dst <;> rw [kind] <;> rfl
    simpa only [AccessRequest.words, which] using ran.steps
  have failure (bad : match request.effect layout tag src with
      | .error _ => True
      | .ok (_, next) => capacity < next.trace.size) :
      ∃ fuel out, Steps blocks mod.returnCount start fuel out ∧ ActivationTrap blocks setup layout slots first capacity out := by
    obtain ⟨_, after, steps, trapped⟩ := runtime.access_trap calls request s.resumes.size (accessLabel s) join invocation tag
      src start.state widthPos widthMax resume mapped args ready.fixed agreement bad
    exact ⟨_, after, enter.trans steps, trapped⟩
  have traceReserved : VeIR.traceCountSlot < VeIR.memoryResultSlot := by decide
  have invocationReserved : VeIR.invocationSlot < VeIR.memoryResultSlot := by decide
  cases effect : request.effect layout tag src with
  | error _ =>
    exact failure (by simp only [effect])
  | ok value =>
    obtain ⟨word, next⟩ := value
    by_cases enough : next.trace.size ≤ capacity
    · obtain ⟨history, sourceTrace, traceMatch, tags⟩ := agreement.trace
      obtain ⟨_, after, stepped, fixed, memory, liveInvocation, ⟨event, appended, emitted⟩, frame, payload⟩ :=
        runtime.access_ok calls request s.resumes.size (accessLabel s) join invocation tag src next start.state word history
          widthPos widthMax resume mapped args ready.fixed agreement sourceTrace traceMatch effect enough
      obtain ⟨actualTag, actualWidth⟩ := AccessRequest.effect_event effect appended
      obtain ⟨call, looked, expectedTag⟩ := tagAt
      have eventTag : IndexedEventTag calls invocation event :=
        ⟨call, looked, actualTag.trans expectedTag, actualWidth ▸ widthPos, actualWidth ▸ widthMax⟩
      have matching : AccessMatches calls layout capacity invocation next after :=
        ⟨memory, ⟨history.push (invocation, event), by simp [sourceTrace, appended], emitted, tags.push eventTag⟩,
          liveInvocation⟩
      have arrived : ExprFrameReady blocks setup layout slots first capacity base vars entered ⟨join, 0, after⟩ :=
        ⟨atJoin after, opened, pool, firstSlot.trans ready.firstSlot, fixed,
          frame.locals ready.locals ⟨by omega, by omega⟩,
          emptyCacheMatches empty, emptyCacheOlder empty⟩
      simp only [ite_true, enough]
      cases dst with
      | none =>
        change t = entered at continuation
        subst t
        exact ⟨_, _, enter.trans stepped, arrived, matching, ⟨fun i a b _ => frame.arena i a b, fun i _ => frame.localInit i⟩⟩
      | some dst =>
        obtain ⟨_, last, copied, complete, loaded, sameMemory, wrote⟩ := veir_access_load_resume_steps
          env.assembly entered t ⟨join, 0, after⟩ layout slots first capacity base dst vars word arrived extension
          (extension.constants.trans env.constantPrefix) continuation empty reserved slice fits (bound dst rfl) env.fixedKind payload
        have afterMatch := (matching.ofMemoryEq sameMemory).afterWrite wrote
          (by omega) (by omega)
        refine ⟨_, last, enter.trans (stepped.trans copied), complete, afterMatch, ⟨?_, ?_⟩⟩
        · intro i traceSlot reservedSlot notDst
          have same : i ≠ base + dst := fun h => notDst (by simp [h])
          rw [wrote.wordCells, ite_eq_right same]
          simpa only [backingCell, sameMemory] using frame.arena i traceSlot reservedSlot
        · intro i notDst
          have same : i ≠ base + dst := fun h => notDst (by simp [h])
          rw [wrote.flagCells, ite_eq_right (fun h => same h.2)]
          simpa only [backingCell, sameMemory] using frame.localInit i
    · simpa only [ite_eq_right enough] using failure (by rw [effect]; exact Nat.lt_of_not_ge enough)

/-- Store payloads are lowered through a truncation to the number of bytes
    written. The load path passes a zero word to the same runtime. -/
@[expose] def accessPayloadExpr (width : Nat) (value : Option Expr) : Expr :=
  value.elim (.literal 64 0) (.cast .trunc (8 * width))

/-- Evaluate the operands and execute a source access. Statement-specific
    updates to the source local array are supplied by `dst`. -/
@[expose] def accessWithOperands (layout : MemoryLayout) (tag : UInt64)
    (width : Nat) (endian : Endian) (addr : Expr) (value : Option Expr)
    (vars : Array (Option UInt64)) (src : Silmaril.Machine.BNIL.State) :
    Except String (UInt64 × Silmaril.Machine.BNIL.State) := do
  let address ← eval vars addr
  let payload ← eval vars (accessPayloadExpr width value)
  (AccessRequest.mk address width endian (value.map fun _ => payload)).effect layout tag src

/-- Compose operand evaluation with the runtime and the continuation. A
    store payload that traps never reaches the access runtime. -/
theorem veir_access_operands_steps {calls : List Invocation} {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    {layout : MemoryLayout} {slots first capacity base invocation : Nat} {trap : VeIRCore.Block}
    {vars : Array (Option UInt64)} {s mid readyForAccess t : VeIR.Output} {start : VeIRCore.Frame}
    (env : ExprEnvironment blocks setup body mod layout slots first capacity trap)
    (runtime : AccessRuntimeAvailable blocks setup layout mod.returnCount slots first capacity body.resumes)
    (ready : ExprFrameReady blocks setup layout slots first capacity base vars s start)
    (slice : first ≤ base) (fits : base + vars.size ≤ slots) (reserved : VeIR.memoryResultSlot < first)
    (dst : Option Nat) (bound : ∀ i, dst = some i → i < vars.size)
    (width : Nat) (endian : Endian) (addr : Expr) (value : Option Expr)
    (kind : value.isSome = !dst.isSome) (widthPos : 0 < width) (widthMax : width ≤ 8)
    (address payload : Ref) (addressValid : addr.validate vars.size = .ok ())
    (payloadValid : (accessPayloadExpr width value).validate vars.size = .ok ())
    (tag : UInt64) (tagAt : InvocationTag calls invocation tag)
    (src : Silmaril.Machine.BNIL.State) (agreement : AccessMatches calls layout capacity invocation src start.state)
    (addressRun : (VeIR.word base addr).run s = .ok (address, mid))
    (payloadRun : (VeIR.word base (accessPayloadExpr width value)).run mid = .ok (payload, readyForAccess))
    (built : (VeIR.emitMemory (dst.map (base + ·)) width endian address payload).run readyForAccess = .ok ((), t))
    (extension : OutputExtends t body) :
    ∃ fuel out, Steps blocks mod.returnCount start fuel out ∧
      match accessWithOperands layout tag width endian addr value vars src with
      | .error _ => ActivationTrap blocks setup layout slots first capacity out
      | .ok (word, next) => if next.trace.size ≤ capacity then
          ExprFrameReady blocks setup layout slots first capacity base
            (dst.elim vars (fun i => vars.set! i (some word))) t out ∧
          AccessMatches calls layout capacity invocation next out.state ∧
          AccessStatementFrame (dst.map (base + ·)) start.state out.state
        else ActivationTrap blocks setup layout slots first capacity out := by
  obtain ⟨_, midOpen⟩ := word_open base addr s address mid ready.openBlock addressRun
  obtain ⟨fromMid, canAccess⟩ := word_open base (accessPayloadExpr width value) mid payload readyForAccess midOpen payloadRun
  obtain ⟨accessExt, _⟩ := veir_emitMemory_mono (dst.map (base + ·)) width endian address payload
    _ _ _ canAccess built
  have afterPayload := accessExt.trans extension
  obtain ⟨fuel, atAddress, addrSteps, addrMemory, addrObs⟩ := veir_word_steps env slice fits addr addressValid ready
    (fromMid.trans afterPayload) addressRun
  cases evaluateAddr : eval vars addr with
  | error _ =>
    rw [evaluateAddr] at addrObs
    have stopped : ActivationTrap blocks setup layout slots first capacity atAddress :=
      ⟨⟨addrObs.1 ▸ env.trapBlock, addrObs.2⟩, env.fixedAfter ready.fixed addrSteps addrMemory⟩
    exact ⟨fuel, atAddress, addrSteps.steps, by
      simpa only [accessWithOperands, evaluateAddr, bind, Except.bind] using stopped⟩
  | ok a =>
    rw [evaluateAddr] at addrObs
    obtain ⟨addrReady, older, w, bits, addressLive⟩ := addrObs
    have equalWidth : w = w64 := by cases w; cases bits; rfl
    subst w
    obtain ⟨_, atPayload, payloadSteps, payloadMemory, payloadObs⟩ := veir_word_steps env slice fits
      (accessPayloadExpr width value) payloadValid addrReady afterPayload payloadRun
    have prefixSteps := addrSteps.steps.trans payloadSteps.steps
    have prefixMemory := payloadMemory.trans addrMemory
    cases evaluatePayload : eval vars (accessPayloadExpr width value) with
    | error _ =>
      rw [evaluatePayload] at payloadObs
      have stopped : ActivationTrap blocks setup layout slots first capacity atPayload :=
        ⟨⟨payloadObs.1 ▸ env.trapBlock, payloadObs.2⟩, env.fixedAfter addrReady.fixed payloadSteps payloadMemory⟩
      exact ⟨_, atPayload, prefixSteps, by
        simpa only [accessWithOperands, evaluateAddr, evaluatePayload, bind, Except.bind] using stopped⟩
    | ok b =>
      rw [evaluatePayload] at payloadObs
      obtain ⟨payloadReady, _, w, bits, payloadLive⟩ := payloadObs
      have equalWidth : w = w64 := by cases w; cases bits; rfl
      subst w
      have gotAddress := (veir_integer_congr address w64 (payloadSteps.frame address.name older.excludes)).trans addressLive
      have data : (value.map (fun _ => b)).getD 0 = b := by
        cases value with
        | some _ => rfl
        | none =>
          have zero : eval vars (accessPayloadExpr width none) = .ok 0 := by rfl
          rw [zero] at evaluatePayload
          simp [← Except.ok.inj evaluatePayload]
      obtain ⟨_, out, accessed, outcome⟩ := veir_memory_suffix_steps env runtime payloadReady slice fits reserved dst bound
        ⟨a, width, endian, value.map (fun _ => b)⟩ (by simpa only [Option.isSome_map] using kind) widthPos widthMax
        address payload gotAddress (data.symm ▸ payloadLive) tag tagAt src (agreement.ofMemoryEq prefixMemory) built extension
      refine ⟨_, out, prefixSteps.trans accessed, ?_⟩
      simp only [accessWithOperands, evaluateAddr, evaluatePayload, bind, Except.bind]
      cases done : (AccessRequest.mk a width endian (value.map fun _ => b)).effect layout tag src with
      | error _ => rw [done] at outcome; exact outcome
      | ok result =>
        rw [done] at outcome
        obtain ⟨word, next⟩ := result
        by_cases enough : next.trace.size ≤ capacity
        · simp only [ite_eq_left enough] at outcome ⊢
          exact ⟨outcome.1, outcome.2.1, ⟨fun i x y z => by
            simpa only [backingCell, prefixMemory] using outcome.2.2.arena i x y z,
            fun i x => by simpa only [backingCell, prefixMemory] using outcome.2.2.localInit i x⟩⟩
        · simpa only [ite_eq_right enough] using outcome

/-- A source access retains the current activation and advances its index.
    Only a load writes a destination local. -/
@[expose] def afterSourceAccess (cfg : SourceConfig) (vars : Array (Option UInt64)) (dst : Option Nat)
    (result : UInt64 × Silmaril.Machine.BNIL.State) : SourceStep :=
  let frame := { cfg.frame with
    index := cfg.frame.index + 1
    vars := dst.elim vars (fun i => vars.set! i (some result.1)) }
  .next { cfg with frame, state := result.2 }

/-- The load's `sourceStep` agrees with operand evaluation and the access
    runtime, including both kinds of memory errors. -/
theorem veir_sourceStep_load (p : Program) (layout : MemoryLayout) (tag : UInt64) (cfg : SourceConfig)
    (block : Silmaril.Machine.BNIL.Block) (vars : Array (Option UInt64)) (dst width : Nat)
    (endian : Endian) (addr : Expr)
    (found : cfg.frame.func.blocks.find? (·.label == cfg.frame.pc) = some block)
    (phi : sourceBlockLocals cfg.frame block = .ok vars)
    (statement : block.body[cfg.frame.index]? = some (.load dst width endian addr)) :
    sourceStep p layout tag cfg = (accessWithOperands layout tag width endian addr none vars cfg.state).map
      (afterSourceAccess cfg vars (some dst)) := by
  have common (locals : Array (Option UInt64)) :
      (do let address ← eval locals addr
          checkAccess layout address width
          let word ← loadBytes cfg.state.memory address width endian
          pure (.next ⟨{cfg.frame with index := cfg.frame.index + 1, vars := locals.set! dst (some word)},
            cfg.stack, {cfg.state with trace := cfg.state.trace.push ⟨tag, .load, address, width, word⟩}⟩) :
        Except String SourceStep) =
      (accessWithOperands layout tag width endian addr none locals cfg.state).map
        (afterSourceAccess cfg locals (some dst)) := by
    simp only [accessWithOperands, accessPayloadExpr, bind, Except.bind, Except.map]
    cases eval locals addr with
    | error _ => rfl
    | ok address =>
      simp only [Option.elim, eval, pure, Except.pure, AccessRequest.effect, bind, Except.bind, Option.map_none]
      cases checkAccess layout address width <;> dsimp only <;> try rfl
      cases loadBytes cfg.state.memory address width endian <;> rfl
  simp only [sourceBlockLocals] at phi
  unfold sourceStep sourceIteration
  dsimp only
  rw [found]
  dsimp only
  split at phi
  · rename_i h
    simp only [h, ite_true, phi, statement]
    rw [← common]
    simp only [bind, Except.bind, pure, Except.pure]
    cases eval vars addr with
    | error _ => rfl
    | ok address =>
      dsimp only
      cases checkAccess layout address width with
      | error _ => rfl
      | ok _ =>
        dsimp only
        cases loadBytes cfg.state.memory address width endian <;> rfl
  · rename_i h
    cases Except.ok.inj phi
    simp only [h, statement]
    rw [← common]
    simp only [bind, Except.bind, pure, Except.pure]
    cases eval cfg.frame.vars addr with
    | error _ => rfl
    | ok address =>
      dsimp only
      cases checkAccess layout address width with
      | error _ => rfl
      | ok _ =>
        dsimp only
        cases loadBytes cfg.state.memory address width endian <;> rfl

/-- Stores check bounds before evaluating the payload in the source. The
    target evaluates the payload first. Either order traps if one fails,
    and successful steps agree on the masked word and the updated memory. -/
theorem veir_sourceStep_store (p : Program) (layout : MemoryLayout) (tag : UInt64) (cfg : SourceConfig)
    (block : Silmaril.Machine.BNIL.Block) (vars : Array (Option UInt64)) (width : Nat)
    (endian : Endian) (addr value : Expr)
    (found : cfg.frame.func.blocks.find? (·.label == cfg.frame.pc) = some block)
    (phi : sourceBlockLocals cfg.frame block = .ok vars)
    (statement : block.body[cfg.frame.index]? = some (.store width endian addr value)) :
    (sourceStep p layout tag cfg).toOption =
      ((accessWithOperands layout tag width endian addr (some value) vars cfg.state).map
        (afterSourceAccess cfg vars none)).toOption := by
  have common (locals : Array (Option UInt64)) :
      (do let address ← eval locals addr
          checkAccess layout address width
          let word := mask (8 * width) (← eval locals value)
          pure (afterSourceAccess cfg locals none (word, ⟨storeBytes cfg.state.memory address width endian word,
            cfg.state.trace.push ⟨tag, .store, address, width, word⟩⟩)) : Except String SourceStep).toOption =
      ((accessWithOperands layout tag width endian addr (some value) locals cfg.state).map
        (afterSourceAccess cfg locals none)).toOption := by
    simp only [accessWithOperands, accessPayloadExpr, Option.elim, eval, bind, Except.bind, Except.map]
    cases eval locals addr with
    | error _ => rfl
    | ok address =>
      cases eval locals value <;> cases access : checkAccess layout address width <;>
        simp [AccessRequest.effect, access, bind, Except.bind, pure, Except.pure, Except.toOption] <;> rfl
  simp only [sourceBlockLocals] at phi
  unfold sourceStep sourceIteration
  dsimp only
  rw [found]
  dsimp only
  split at phi
  · rename_i h
    simp only [h, ite_true, phi, statement]
    rw [← common]
    simp only [bind, Except.bind, pure, Except.pure]
    cases eval vars addr with
    | error _ => rfl
    | ok address =>
      dsimp only
      cases checkAccess layout address width with
      | error _ => rfl
      | ok _ =>
        dsimp only
        cases eval vars value <;> rfl
  · rename_i h
    cases Except.ok.inj phi
    simp only [h, statement]
    rw [← common]
    simp only [bind, Except.bind, pure, Except.pure]
    cases eval cfg.frame.vars addr with
    | error _ => rfl
    | ok address =>
      dsimp only
      cases checkAccess layout address width with
      | error _ => rfl
      | ok _ =>
        dsimp only
        cases eval cfg.frame.vars value <;> rfl

/-- The frame after a memory source step. The only local change is the load
    destination. The wire trace and shared memory advance together. -/
@[expose] def AccessStepMatches (calls : List Invocation) (blocks : Blocks) (setup : VeIR.Output) (layout : MemoryLayout)
    (slots first capacity base invocation : Nat) (dst : Option Nat) (t : VeIR.Output)
    (start out : VeIRCore.Frame) (before : SourceConfig) (stepped : Option SourceStep) : Prop :=
  match stepped with
  | none => ActivationTrap blocks setup layout slots first capacity out
  | some (.returned _ _) => False
  | some (.next next) => if next.state.trace.size ≤ capacity then
      next.stack = before.stack ∧
      ExprFrameReady blocks setup layout slots first capacity base next.frame.vars t out ∧
      AccessMatches calls layout capacity invocation next.state out.state ∧
      AccessStatementFrame (dst.map (base + ·)) start.state out.state
    else ActivationTrap blocks setup layout slots first capacity out

private theorem accessStepMatches_of_observation {calls : List Invocation} {blocks : Blocks} {setup : VeIR.Output} {layout : MemoryLayout}
    {slots first cap base invocation : Nat} {dst : Option Nat} {t : VeIR.Output} {start out : VeIRCore.Frame}
    (cfg : SourceConfig) (vars : Array (Option UInt64)) (effect : Except String (UInt64 × Silmaril.Machine.BNIL.State))
    (observed : match effect with
      | .error _ => ActivationTrap blocks setup layout slots first cap out
      | .ok (word, next) => if next.trace.size ≤ cap then
          ExprFrameReady blocks setup layout slots first cap base (dst.elim vars (fun i => vars.set! i (some word))) t out ∧
          AccessMatches calls layout cap invocation next out.state ∧
          AccessStatementFrame (dst.map (base + ·)) start.state out.state
        else ActivationTrap blocks setup layout slots first cap out) :
    AccessStepMatches calls blocks setup layout slots first cap base invocation dst t start out
      cfg (effect.map (afterSourceAccess cfg vars dst)).toOption := by
  cases effect with
  | error _ => exact observed
  | ok result =>
    rcases result with ⟨word, next⟩
    by_cases fits : next.trace.size ≤ cap
    · simp only [AccessStepMatches, Except.map, Except.toOption, afterSourceAccess, ite_eq_left fits, true_and]
      simpa only [ite_eq_left fits] using observed
    · simpa only [AccessStepMatches, Except.map, Except.toOption, afterSourceAccess, ite_eq_right fits] using observed

private theorem load_payload_zero (base : Nat) (width : Nat) :
    VeIR.word base (accessPayloadExpr width none) = VeIR.lit 0 := by
  simp [accessPayloadExpr, VeIR.word, VeIR.expression, Expr.width, VeIR.convert, VeIR.lit, show mask 64 0 = 0 by decide]

/-- Execute a compiled load with the actual BNIL `sourceStep` as its
    observation. On success the continuation installs the loaded word. -/
theorem veir_activationLoad_steps {calls : List Invocation} {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    {layout : MemoryLayout} {slots first capacity base invocation : Nat} {trap : VeIRCore.Block}
    {vars : Array (Option UInt64)} {s t : VeIR.Output} {start : VeIRCore.Frame}
    (env : ExprEnvironment blocks setup body mod layout slots first capacity trap)
    (runtime : AccessRuntimeAvailable blocks setup layout mod.returnCount slots first capacity body.resumes)
    (ready : ExprFrameReady blocks setup layout slots first capacity base vars s start)
    (slice : first ≤ base) (fits : base + vars.size ≤ slots) (reserved : VeIR.memoryResultSlot < first)
    (dst width : Nat) (endian : Endian) (addr : Expr) (dstBound : dst < vars.size)
    (widthPos : 0 < width) (widthMax : width ≤ 8) (addressValid : addr.validate vars.size = .ok ())
    (p : Program) (id depth : Nat) (ancestors : List Nat) (tag : UInt64) (tagAt : InvocationTag calls invocation tag) (cfg : SourceConfig)
    (block : Silmaril.Machine.BNIL.Block)
    (found : cfg.frame.func.blocks.find? (·.label == cfg.frame.pc) = some block)
    (phi : sourceBlockLocals cfg.frame block = .ok vars)
    (statement : block.body[cfg.frame.index]? = some (.load dst width endian addr))
    (agreement : AccessMatches calls layout capacity invocation cfg.state start.state)
    (built : (activationStatement p id base depth ancestors (.load dst width endian addr)).run s = .ok (PUnit.unit, t))
    (extension : OutputExtends t body) :
    ∃ fuel out, Steps blocks mod.returnCount start fuel out ∧
      AccessStepMatches calls blocks setup layout slots first capacity base invocation (some dst) t start out cfg
        (sourceStep p layout tag cfg).toOption := by
  simp only [activationStatement, StateT.run_bind] at built
  obtain ⟨⟨address, mid⟩, addressRun, rest⟩ := veir_except_bind_ok built
  obtain ⟨⟨payload, prepared⟩, payloadRun, memRun⟩ := veir_except_bind_ok rest
  rw [← load_payload_zero base width] at payloadRun
  obtain ⟨fuel, out, ran, outcome⟩ := veir_access_operands_steps env runtime ready slice fits reserved
    (some dst) (fun _ h => Option.some.inj h ▸ dstBound) width endian addr none rfl widthPos widthMax
    address payload addressValid (by rfl) tag tagAt cfg.state agreement addressRun payloadRun memRun extension
  rw [veir_sourceStep_load p layout tag cfg block vars dst width endian addr found phi statement]
  exact ⟨fuel, out, ran, accessStepMatches_of_observation cfg vars _ outcome⟩

/-- Execute a compiled store with the actual BNIL `sourceStep` as its
    observation. A store updates the byte and trace buffers and keeps the
    source local values. -/
theorem veir_activationStore_steps {calls : List Invocation} {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    {layout : MemoryLayout} {slots first capacity base invocation : Nat} {trap : VeIRCore.Block}
    {vars : Array (Option UInt64)} {s t : VeIR.Output} {start : VeIRCore.Frame}
    (env : ExprEnvironment blocks setup body mod layout slots first capacity trap)
    (runtime : AccessRuntimeAvailable blocks setup layout mod.returnCount slots first capacity body.resumes)
    (ready : ExprFrameReady blocks setup layout slots first capacity base vars s start)
    (slice : first ≤ base) (fits : base + vars.size ≤ slots) (reserved : VeIR.memoryResultSlot < first)
    (width : Nat) (endian : Endian) (addr value : Expr)
    (widthPos : 0 < width) (widthMax : width ≤ 8) (addressValid : addr.validate vars.size = .ok ())
    (valueValid : value.validate vars.size = .ok ()) (valueWidth : value.width = 8 * width)
    (p : Program) (id depth : Nat) (ancestors : List Nat) (tag : UInt64) (tagAt : InvocationTag calls invocation tag) (cfg : SourceConfig)
    (block : Silmaril.Machine.BNIL.Block)
    (found : cfg.frame.func.blocks.find? (·.label == cfg.frame.pc) = some block)
    (phi : sourceBlockLocals cfg.frame block = .ok vars)
    (statement : block.body[cfg.frame.index]? = some (.store width endian addr value))
    (agreement : AccessMatches calls layout capacity invocation cfg.state start.state)
    (built : (activationStatement p id base depth ancestors (.store width endian addr value)).run s = .ok (PUnit.unit, t))
    (extension : OutputExtends t body) :
    ∃ fuel out, Steps blocks mod.returnCount start fuel out ∧
      AccessStepMatches calls blocks setup layout slots first capacity base invocation none t start out cfg
        (sourceStep p layout tag cfg).toOption := by
  simp only [activationStatement, VeIR.emitStore, StateT.run_bind] at built
  obtain ⟨⟨address, mid⟩, addressRun, rest⟩ := veir_except_bind_ok built
  obtain ⟨⟨payload, prepared⟩, payloadRun, memRun⟩ := veir_except_bind_ok rest
  have emittedPayload : (VeIR.word base (accessPayloadExpr width (some value))).run mid = .ok (payload, prepared) := by
    simpa only [accessPayloadExpr, Option.elim, Nat.mul_comm 8 width] using payloadRun
  have checkedPayload : (accessPayloadExpr width (some value)).validate vars.size = .ok () := by
    have positive : 0 < 8 * width := by omega
    have maxWidth : 8 * width ≤ 64 := by omega
    simp [accessPayloadExpr, Expr.validate, valueWidth, valueValid, positive, maxWidth, bind, Except.bind,
      pure, Except.pure]
  obtain ⟨fuel, out, ran, outcome⟩ := veir_access_operands_steps env runtime ready slice fits reserved
    none (fun _ h => by cases h) width endian addr (some value) rfl widthPos widthMax
    address payload addressValid checkedPayload tag tagAt cfg.state agreement addressRun emittedPayload memRun extension
  rw [veir_sourceStep_store p layout tag cfg block vars width endian addr value found phi statement]
  exact ⟨fuel, out, ran, accessStepMatches_of_observation cfg vars _ outcome⟩

end Silmaril.Proofs.Machine.BNIL.VeIRSound
