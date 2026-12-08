module

public import Silmaril.Machine.BNIL.VeIRDraft

public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

/-- An open block may gain instructions or a terminator. Once its predecessor
    is closed the entire block is preserved, including the instruction body. -/
structure DraftExtends (before after : VeIR.DraftBlock) : Prop where
  label : after.label = before.label
  args : after.args = before.args
  body : before.body.toList <+: after.body.toList
  closed : before.term.isSome → after = before

theorem DraftExtends.refl (b : VeIR.DraftBlock) : DraftExtends b b :=
  ⟨rfl, rfl, ⟨[], by simp⟩, fun _ => rfl⟩

theorem DraftExtends.trans {a b c : VeIR.DraftBlock} (ab : DraftExtends a b) (bc : DraftExtends b c) :
    DraftExtends a c := by
  refine ⟨bc.label.trans ab.label, bc.args.trans ab.args, ab.body.trans bc.body, ?_⟩
  intro closed
  have eq := ab.closed closed
  rw [eq] at bc
  exact bc.closed closed

/-- Extensions are indexed by block position. Freshness and dominance are
    separate from preservation of the builder's existing output. -/
structure OutputExtends (before after : VeIR.Output) : Prop where
  blocks : ∀ (i : Nat) (b : VeIR.DraftBlock), before.blocks[i]? = some b → ∃ c, after.blocks[i]? = some c ∧ DraftExtends b c
  constants : before.constantDecls.toList <+: after.constantDecls.toList
  resumes : before.resumes.toList <+: after.resumes.toList
  nextName : before.nextName ≤ after.nextName
  nextSlot : before.nextSlot ≤ after.nextSlot

theorem OutputExtends.refl (s : VeIR.Output) : OutputExtends s s :=
  ⟨fun _ b h => ⟨b, h, DraftExtends.refl b⟩, ⟨[], by simp⟩, ⟨[], by simp⟩, Nat.le_refl _, Nat.le_refl _⟩

theorem OutputExtends.trans {a b c : VeIR.Output} (ab : OutputExtends a b) (bc : OutputExtends b c) :
    OutputExtends a c := by
  refine ⟨?_, ab.constants.trans bc.constants, ab.resumes.trans bc.resumes,
    Nat.le_trans ab.nextName bc.nextName, Nat.le_trans ab.nextSlot bc.nextSlot⟩
  intro i old found
  obtain ⟨mid, midFound, midExt⟩ := ab.blocks i old found
  obtain ⟨new, newFound, newExt⟩ := bc.blocks i mid midFound
  exact ⟨new, newFound, midExt.trans newExt⟩

theorem OutputExtends.keepsClosed {a b : VeIR.Output} (extendsOutput : OutputExtends a b)
    (i : Nat) (blk : VeIR.DraftBlock) (found : a.blocks[i]? = some blk) (closed : blk.term.isSome) :
    b.blocks[i]? = some blk := by
  obtain ⟨_, new, ext⟩ := extendsOutput.blocks i blk found
  simpa only [ext.closed closed] using new

/-- A preservation specification for a builder computation from a particular
    state. The postcondition can also track which block is open. -/
def EmitMono {α : Type} (pre : VeIR.Output → Prop) (emit : VeIR.Emit α)
    (post : α → VeIR.Output → Prop) : Prop :=
  ∀ before result after, pre before → emit.run before = .ok (result, after) →
    OutputExtends before after ∧ post result after

theorem EmitMono.bind {α β : Type} {pre : VeIR.Output → Prop} {post : β → VeIR.Output → Prop}
    {mid : α → VeIR.Output → Prop} {emit : VeIR.Emit α} {next : α → VeIR.Emit β}
    (emitMono : EmitMono pre emit mid) (nextMono : ∀ x, EmitMono (mid x) (next x) post) :
    EmitMono pre (emit >>= next) post := by
  intro before result after precond executed
  rw [StateT.run_bind] at executed
  cases first : emit.run before with
  | error msg =>
    rw [first] at executed
    cases executed
  | ok step =>
    obtain ⟨x, state⟩ := step
    rw [first] at executed
    have second : (next x).run state = .ok (result, after) := executed
    obtain ⟨a, h⟩ := emitMono _ _ _ precond first
    obtain ⟨b, postcond⟩ := nextMono _ _ _ _ h second
    exact ⟨a.trans b, postcond⟩

theorem EmitMono.weaken {α : Type} {pre pre' : VeIR.Output → Prop} {post post' : α → VeIR.Output → Prop}
    {emit : VeIR.Emit α} (proof : EmitMono pre emit post)
    (before : ∀ s, pre' s → pre s) (after : ∀ x s, post x s → post' x s) : EmitMono pre' emit post' := by
  intro s x t h run
  obtain ⟨ext, postcond⟩ := proof s x t (before s h) run
  exact ⟨ext, after x t postcond⟩

/-- The current block exists and still accepts instructions and a terminator. -/
def OpenPoint (state : VeIR.Output) : Prop :=
  ∃ blk, state.blocks[state.point]? = some blk ∧ blk.term = none

private theorem getElem_some_bound {α : Type} {as : Array α} {i : Nat} {a : α}
    (h : as[i]? = some a) : i < as.size := by
  by_cases valid : i < as.size
  · exact valid
  · rw [Array.getElem?_eq_none (Nat.le_of_not_gt valid)] at h
    cases h

private theorem modify_current {s : VeIR.Output} (f : VeIR.DraftBlock → VeIR.DraftBlock)
    (current : ∀ b, s.blocks[s.point]? = some b → DraftExtends b (f b)) :
    OutputExtends s {s with blocks := s.blocks.modify s.point f} := by
  refine ⟨?_, ⟨[], by simp⟩, ⟨[], by simp⟩, Nat.le_refl _, Nat.le_refl _⟩
  intro i old oldAt
  rw [Array.getElem?_modify, oldAt]
  by_cases atPoint : s.point = i
  · subst i
    exact ⟨f old, by simp, current old oldAt⟩
  · exact ⟨old, by simp [atPoint], DraftExtends.refl old⟩

theorem veir_append_mono (instr : Instruction) : EmitMono OpenPoint (VeIR.addInstruction instr) (fun _ => OpenPoint) := by
  intro before result after ready executed
  obtain ⟨openBlock, found, empty⟩ := ready
  cases Except.ok.inj executed
  refine ⟨modify_current _ ?_, ?_⟩
  · intro b certain
    cases Option.some.inj (certain.symm.trans found)
    exact ⟨rfl, rfl, ⟨[instr], by simp⟩, by simp [empty]⟩
  · refine ⟨{openBlock with body := openBlock.body.push instr}, ?_, empty⟩
    simp [Array.getElem?_modify, found]

theorem veir_terminate_mono (term : Terminator) : EmitMono OpenPoint (VeIR.terminate term) (fun _ _ => True) := by
  intro before result after ready executed
  obtain ⟨openBlock, found, empty⟩ := ready
  cases Except.ok.inj executed
  refine ⟨modify_current _ ?_, trivial⟩
  intro b certain
  cases Option.some.inj (certain.symm.trans found)
  exact ⟨rfl, rfl, ⟨[], by simp⟩, by simp [empty]⟩

theorem veir_begin_mono (label : String) (args : List Ref) :
    EmitMono (fun _ => True) (VeIR.begin label args) (fun _ => OpenPoint) := by
  intro before result after _ executed
  cases Except.ok.inj executed
  refine ⟨⟨?_, ⟨[], by simp⟩, ⟨[], by simp⟩, Nat.le_refl _, Nat.le_refl _⟩, ⟨⟨label, args, #[], none⟩, ?_, rfl⟩⟩
  · exact fun i old found => ⟨old, (Array.getElem?_push_lt (getElem_some_bound found)).trans ((Array.getElem?_eq_getElem (getElem_some_bound found)).symm.trans found), DraftExtends.refl old⟩
  · exact Array.getElem?_push_size

theorem veir_fresh_mono (tag : String) (pre : VeIR.Output → Prop)
    (stable : ∀ s, pre s → pre {s with nextName := s.nextName + 1}) :
    EmitMono pre (VeIR.fresh tag) (fun _ => pre) := by
  intro before result after h executed
  cases Except.ok.inj executed
  exact ⟨⟨fun _ b mem => ⟨b, mem, DraftExtends.refl b⟩, ⟨[], by simp⟩, ⟨[], by simp⟩,
    Nat.le_succ _, Nat.le_refl _⟩, stable before h⟩

theorem veir_reserveLocals_mono (count : Nat) (pre : VeIR.Output → Prop)
    (stable : ∀ s, pre s → pre {s with nextSlot := s.nextSlot + count}) :
    EmitMono pre (VeIR.reserveLocals count) (fun _ => pre) := by
  intro before result after h executed
  cases Except.ok.inj executed
  exact ⟨⟨fun _ b mem => ⟨b, mem, DraftExtends.refl b⟩, ⟨[], by simp⟩, ⟨[], by simp⟩,
    Nat.le_refl _, Nat.le_add_right _ _⟩, stable before h⟩

theorem veir_inst_mono (op : Op) : EmitMono OpenPoint (VeIR.inst op) (fun _ => OpenPoint) := by
  unfold VeIR.inst
  refine EmitMono.bind (veir_fresh_mono "v" OpenPoint (fun _ h => h)) ?_
  intro freshName
  apply EmitMono.bind (veir_append_mono (.bind ("%" ++ freshName) op))
  intro _ before result after ready done
  cases Except.ok.inj done
  exact ⟨OutputExtends.refl _, ready⟩

theorem veir_constant_mono (n : UInt64) (width : Nat) :
    EmitMono OpenPoint (VeIR.constant n width) (fun _ => OpenPoint) := by
  intro before result after ready executed
  unfold VeIR.constant at executed
  rw [StateT.run_bind, StateT.run_get] at executed
  simp only [pure, Except.pure, bind, Except.bind] at executed
  cases pool : before.constants[(width, n)]? with
  | some hit =>
    rw [pool] at executed
    cases Except.ok.inj executed
    exact ⟨OutputExtends.refl _, ready⟩
  | none =>
    rw [pool] at executed
    cases checked : Width.checked width with
    | error msg =>
      rw [checked] at executed
      cases executed
    | ok w =>
      rw [checked] at executed
      cases Except.ok.inj executed
      let instr := Instruction.bind ("%" ++ s!"k{before.nextName}") (.const w (mask width n))
      exact ⟨⟨fun _ b mem => ⟨b, mem, DraftExtends.refl b⟩, ⟨[instr], by simp [instr]⟩, ⟨[], by simp⟩,
        Nat.le_succ _, Nat.le_refl _⟩, ready⟩

/-- Appending an entire dispatch tree changes only the active point and
    appends its already-complete blocks. -/
theorem veir_emitDispatch_mono (label : String) (tree : VeIR.Dispatch) :
    EmitMono (fun _ => True) (VeIR.emitDispatch label tree) (fun _ _ => True) := by
  intro before result after _ executed
  cases Except.ok.inj executed
  refine ⟨⟨?_, ⟨[], by simp⟩, ⟨[], by simp⟩, Nat.le_refl _, Nat.le_refl _⟩, trivial⟩
  exact fun i b found => ⟨b, (Array.getElem?_append_left (getElem_some_bound found)).trans found, DraftExtends.refl b⟩

/-- Builder fragments that return with an open current block. -/
abbrev OpenEmit {α : Type} (emit : VeIR.Emit α) : Prop := EmitMono OpenPoint emit (fun _ => OpenPoint)

private theorem openPure {α : Type} (value : α) : OpenEmit (pure value) := by
  intro s _ _ ready executed
  cases Except.ok.inj executed
  exact ⟨OutputExtends.refl s, ready⟩

private theorem openLift {α : Type} (action : Except String α) : OpenEmit (liftM action) := by
  intro s x t ready executed
  cases action with
  | error msg => cases executed
  | ok y =>
    cases Except.ok.inj executed
    exact ⟨OutputExtends.refl s, ready⟩

private theorem openGet : OpenEmit (get : VeIR.Emit VeIR.Output) := by
  intro s _ _ ready executed
  cases Except.ok.inj executed
  exact ⟨OutputExtends.refl s, ready⟩

private theorem openCache (f : Std.HashMap Nat Ref → Std.HashMap Nat Ref) :
    OpenEmit (modify fun s => {s with localValues := f s.localValues}) := by
  intro s _ _ ready executed
  cases Except.ok.inj executed
  exact ⟨⟨fun _ b found => ⟨b, found, DraftExtends.refl b⟩, ⟨[], by simp⟩, ⟨[], by simp⟩,
    Nat.le_refl _, Nat.le_refl _⟩, ready⟩

private theorem openThen {α β : Type} {x : VeIR.Emit α} {f : α → VeIR.Emit β}
    (hx : OpenEmit x) (hf : ∀ a, OpenEmit (f a)) : OpenEmit (x >>= f) := EmitMono.bind hx hf

private theorem openConvert (r : Ref) (src dst : Nat) (signed : Bool) : OpenEmit (VeIR.convert r src dst signed) := by
  unfold VeIR.convert
  split
  · exact openPure _
  · exact openThen (openLift _) (fun _ => openThen (openLift _) fun _ => veir_inst_mono _)

private theorem openSelect (test yes no : Ref) (w : Nat) : OpenEmit (VeIR.select test yes no w) :=
  openThen (openLift _) fun _ => veir_inst_mono _

private theorem openBin (op : BinOp) (a b : Ref) (w : Nat) : OpenEmit (VeIR.bin op a b w) :=
  openThen (openLift _) fun _ => veir_inst_mono _

private theorem openCmp (op : Pred) (a b : Ref) (w : Nat) : OpenEmit (VeIR.cmp op a b w) :=
  openThen (openLift _) fun _ => veir_inst_mono _

private theorem openLoad (ptr : Ref) (elem : Element) : OpenEmit (VeIR.load ptr elem) := veir_inst_mono _

private theorem openFresh (tag : String) : OpenEmit (VeIR.fresh tag) :=
  veir_fresh_mono _ _ (fun _ h => h)

private theorem openInitialized (ptr : Ref) : OpenEmit (VeIR.requireInitialized ptr) := by
  unfold VeIR.requireInitialized
  refine openThen (openLoad _ _) fun _ => openThen (veir_constant_mono _ _) fun _ =>
    openThen (openCmp _ _ _ _) fun _ => openThen (openFresh _) fun _ => ?_
  exact EmitMono.bind (veir_terminate_mono _) (fun _ => veir_begin_mono _ _)

private theorem openReadLocal (slot : Nat) : OpenEmit (VeIR.readLocal slot) := by
  unfold VeIR.readLocal
  refine openThen openGet fun state => ?_
  split
  · exact openPure _
  · refine openThen openGet fun _ => ?_
    split
    · exact openThen openGet fun cached => openThen (openInitialized _) fun _ =>
        openThen (openCache (fun _ => cached.localValues)) fun _ =>
        openThen (openLoad _ _) fun value => openThen (openCache (·.insert slot value)) fun _ => openPure _
    · exact openThen (openLoad _ _) fun value => openThen (openCache (·.insert slot value)) fun _ => openPure _

private theorem openShift (op : BinOp) (w rw : Nat) (a b : Ref) : OpenEmit (VeIR.emitShift op w rw a b) := by
  unfold VeIR.emitShift
  split
  · exact openThen (openConvert _ _ _ _) fun _ => openBin _ _ _ _
  · refine openThen (openConvert _ _ _ _) fun _ => openThen (veir_constant_mono _ _) fun _ =>
      openThen (openCmp _ _ _ _) fun _ => openThen (veir_constant_mono _ _) fun _ =>
      openThen (openSelect _ _ _ _) fun _ => openThen (openConvert _ _ _ _) fun _ =>
      openThen (openBin _ _ _ _) fun _ => openThen (veir_constant_mono _ _) fun _ => ?_
    split
    · exact openThen (openCmp _ _ _ _) fun _ => openThen (veir_constant_mono _ _) fun _ =>
        openThen (openSelect _ _ _ _) fun _ => openSelect _ _ _ _
    · exact openThen (openPure _) fun _ => openSelect _ _ _ _

/-- Expressions preserve closed blocks and previously reserved locals and
    continuations. Every successful expression leaves an open continuation. -/
theorem veir_expression_mono (base : Nat) (e : Expr) : OpenEmit (VeIR.expression base e) := by
  induction e with
  | literal width value => exact veir_constant_mono _ _
  | var width slot => exact openThen (openReadLocal _) fun _ => openConvert _ _ _ _
  | unary op arg ih =>
    cases op
    exact openThen ih fun _ => openThen (veir_constant_mono _ _) fun _ => openBin _ _ _ _
  | cast op width arg ih => exact openThen ih fun _ => openConvert _ _ _ _
  | binary op lhs rhs leftIH rightIH =>
    rw [VeIR.expression]
    refine openThen leftIH fun _ => openThen rightIH fun _ => ?_
    split
    · exact openShift _ _ _ _ _
    · split
      · exact openCmp _ _ _ _
      · exact openBin _ _ _ _
  | select cond yes no condIH yesIH noIH =>
    have continuation (choice : Ref) : OpenEmit (do
      let onTrue ← VeIR.fresh "select_true"
      let onFalse ← VeIR.fresh "select_false"
      let join ← VeIR.fresh "select_join"
      let result := VeIR.intRef ("%" ++ (← VeIR.fresh "selected")) (← Width.checked yes.width)
      VeIR.condBranch choice onTrue onFalse
      VeIR.begin onTrue
      VeIR.branch join [← VeIR.expression base yes]
      VeIR.begin onFalse
      VeIR.branch join [← VeIR.expression base no]
      VeIR.begin join [result]
      return result) := by
      refine openThen (openFresh _) fun _ => openThen (openFresh _) fun _ => openThen (openFresh _) fun _ =>
        openThen (openFresh _) fun _ => openThen (openLift _) fun _ => ?_
      apply EmitMono.bind (veir_terminate_mono _)
      intro _
      apply EmitMono.bind (veir_begin_mono _ _)
      intro _
      apply EmitMono.bind yesIH
      intro _
      apply EmitMono.bind (veir_terminate_mono _)
      intro _
      apply EmitMono.bind (veir_begin_mono _ _)
      intro _
      apply EmitMono.bind noIH
      intro _
      apply EmitMono.bind (veir_terminate_mono _)
      intro _
      exact EmitMono.bind (veir_begin_mono _ _) fun _ => openPure _
    rw [VeIR.expression]
    refine openThen condIH fun _ => ?_
    split
    · exact openThen (openPure _) continuation
    · exact openThen (veir_constant_mono _ _) fun _ => openThen (openCmp _ _ _ _) continuation

private abbrev SealEmit (emit : VeIR.Emit Unit) : Prop := EmitMono OpenPoint emit (fun _ _ => True)

private theorem openIsNonzero (r : Ref) : OpenEmit (VeIR.isNonzero r) :=
  openThen (veir_constant_mono _ _) fun _ => openCmp _ _ _ _

private theorem openGepDyn (base : Ref) (elem : Element) (index : Ref) : OpenEmit (VeIR.gepDyn base elem index) :=
  veir_inst_mono _

private theorem openStore (r ptr : Ref) (elem : Element) : OpenEmit (VeIR.store r ptr elem) :=
  veir_append_mono _

private theorem openWriteLocal (slot : Nat) (r : Ref) : OpenEmit (VeIR.writeLocal slot r) := by
  unfold VeIR.writeLocal
  refine openThen (openStore _ _ _) fun _ => openThen openGet fun _ => ?_
  split
  · exact openThen (veir_constant_mono _ _) fun _ => openThen (openStore _ _ _) fun _ => openCache (·.insert slot r)
  · exact openCache (·.insert slot r)

private theorem sealBranch (dest : String) (args : List Ref) : SealEmit (VeIR.branch dest args) := veir_terminate_mono _

private theorem sealCond (cond : Ref) (yes no : String) : SealEmit (VeIR.condBranch cond yes no) :=
  veir_terminate_mono _

private theorem sealAfterOpen {α : Type} {emit : VeIR.Emit α} {close : α → VeIR.Emit Unit}
    (openProof : OpenEmit emit) (sealProof : ∀ x, SealEmit (close x)) : SealEmit (emit >>= close) :=
  EmitMono.bind openProof sealProof

/-- The memory-region test and its success continuation extend the existing
    CFG and leave finished blocks intact. -/
theorem veir_regionDispatch_mono (region : MemRegion) (index offset : Nat) (next : String) :
    EmitMono (fun _ => True) (VeIR.regionDispatch region index offset next) (fun _ _ => True) := by
  unfold VeIR.regionDispatch
  refine EmitMono.bind (veir_begin_mono _ _) fun _ => ?_
  refine sealAfterOpen (veir_constant_mono _ _) fun _ => sealAfterOpen (openBin _ _ _ _) fun _ =>
    sealAfterOpen (openCmp _ _ _ _) fun _ => sealAfterOpen (veir_constant_mono _ _) fun _ =>
    sealAfterOpen (openCmp _ _ _ _) fun _ => sealAfterOpen (openBin _ _ _ _) fun _ =>
    sealAfterOpen (openCmp _ _ _ _) fun _ => sealAfterOpen (openBin _ _ _ _) fun _ =>
    sealAfterOpen (openBin _ _ _ _) fun _ => ?_
  refine EmitMono.bind (sealCond _ _ _) fun _ => EmitMono.bind (veir_begin_mono _ _) fun _ =>
    sealAfterOpen (openGepDyn _ _ _) fun _ => ?_
  split
  · exact sealAfterOpen (openPure _) fun _ => sealAfterOpen (openGepDyn _ _ _) fun _ => sealBranch _ _
  · exact sealAfterOpen (veir_constant_mono _ _) fun _ => sealAfterOpen (openBin _ _ _ _) fun _ =>
      sealAfterOpen (openGepDyn _ _ _) fun _ => sealBranch _ _

/-- The byte loop has a separate well-formed builder continuation for the
    writing and reading arms. Both close their current block on completion. -/
theorem veir_memoryLoop_mono : EmitMono (fun _ => True) VeIR.memoryLoop (fun _ _ => True) := by
  unfold VeIR.memoryLoop
  refine EmitMono.bind (veir_begin_mono _ _) fun _ => EmitMono.bind (veir_constant_mono _ _) fun _ =>
    EmitMono.bind (sealBranch _ _) fun _ => EmitMono.bind (veir_begin_mono _ _) fun _ =>
    EmitMono.bind (openCmp _ _ _ _) fun _ => EmitMono.bind (sealCond _ _ _) fun _ =>
    EmitMono.bind (veir_begin_mono _ _) fun _ => ?_
  refine EmitMono.bind (veir_constant_mono _ _) fun _ => EmitMono.bind (openBin _ _ _ _) fun _ =>
    EmitMono.bind (openBin _ _ _ _) fun _ => EmitMono.bind (openIsNonzero _) fun _ =>
    EmitMono.bind (openSelect _ _ _ _) fun _ => EmitMono.bind (veir_constant_mono _ _) fun _ =>
    EmitMono.bind (openBin _ _ _ _) fun _ => EmitMono.bind (openGepDyn _ _ _) fun _ =>
    EmitMono.bind (openGepDyn _ _ _) fun _ => EmitMono.bind (openBin _ _ _ _) fun _ =>
    EmitMono.bind (openIsNonzero _) fun _ => EmitMono.bind (sealCond _ _ _) fun _ => ?_
  refine EmitMono.bind (veir_begin_mono _ _) fun _ => EmitMono.bind (openBin _ _ _ _) fun _ =>
    EmitMono.bind (openConvert _ _ _ _) fun _ => EmitMono.bind (openStore _ _ _) fun _ =>
    EmitMono.bind (veir_constant_mono _ _) fun _ => EmitMono.bind (openStore _ _ _) fun _ =>
    EmitMono.bind (sealBranch _ _) fun _ => EmitMono.bind (veir_begin_mono _ _) fun _ =>
    EmitMono.bind (openInitialized _) fun _ => EmitMono.bind (openLoad _ _) fun _ =>
    EmitMono.bind (openConvert _ _ _ _) fun _ => EmitMono.bind (openBin _ _ _ _) fun _ =>
    EmitMono.bind (openBin _ _ _ _) fun _ => sealBranch _ _

private theorem openForIn {α : Type} (items : List α) (body : α → VeIR.Emit (ForInStep Unit))
    (mono : ∀ item ∈ items, OpenEmit (body item)) : OpenEmit (forIn items () fun item _ => body item) := by
  induction items with
  | nil => exact openPure _
  | cons first rest ih =>
    rw [List.forIn_cons]
    refine openThen (mono first List.mem_cons_self) fun status => ?_
    cases status with
    | done => exact openPure _
    | yield u =>
      cases u
      exact ih (fun item mem => mono item (List.mem_cons_of_mem _ mem))

/-- Trace emission preserves all previously closed output blocks. This result
    concerns builder output, independently of the runtime capacity decision. -/
theorem veir_emitEvent_mono (cap : Nat) : EmitMono (fun _ => True) (VeIR.emitEvent cap) (fun _ _ => True) := by
  unfold VeIR.emitEvent
  refine EmitMono.bind (veir_begin_mono _ _) fun _ => EmitMono.bind (openReadLocal _) fun _ =>
    EmitMono.bind (veir_constant_mono _ _) fun _ => EmitMono.bind (openCmp _ _ _ _) fun _ =>
    EmitMono.bind (sealCond _ _ _) fun _ => EmitMono.bind (veir_begin_mono _ _) fun _ =>
    EmitMono.bind (openIsNonzero _) fun _ => EmitMono.bind (openSelect _ _ _ _) fun _ =>
    EmitMono.bind (openWriteLocal _ _) fun _ => EmitMono.bind (openReadLocal _) fun _ => ?_
  refine EmitMono.bind (veir_constant_mono _ _) fun _ => EmitMono.bind (openBin _ _ _ _) fun _ =>
    EmitMono.bind (veir_constant_mono _ _) fun _ => EmitMono.bind (openBin _ _ _ _) fun _ =>
    EmitMono.bind (openBin _ _ _ _) fun _ => EmitMono.bind (openBin _ _ _ _) fun _ =>
    EmitMono.bind (veir_constant_mono _ _) fun _ => EmitMono.bind (openBin _ _ _ _) fun _ => ?_
  refine EmitMono.bind (openForIn _ _ ?_) fun _ => ?_
  · intro item _
    rcases item with ⟨value, index⟩
    dsimp only
    split
    · exact openThen (openPure _) fun _ => openThen (openGepDyn _ _ _) fun _ =>
        openThen (openStore _ _ _) fun _ => openPure _
    · exact openThen (veir_constant_mono _ _) fun _ => openThen (openBin _ _ _ _) fun _ =>
        openThen (openGepDyn _ _ _) fun _ => openThen (openStore _ _ _) fun _ => openPure _
  · exact sealAfterOpen (veir_constant_mono _ _) fun _ => sealAfterOpen (openBin _ _ _ _) fun _ =>
      sealAfterOpen (openWriteLocal _ _) fun _ => sealBranch _ _

private theorem pureMono {α : Type} (value : α) (pre : VeIR.Output → Prop) : EmitMono pre (pure value) (fun _ => pre) := by
  intro s _ _ h executed
  cases Except.ok.inj executed
  exact ⟨OutputExtends.refl s, h⟩

theorem EmitMono.forIn {α β : Type} (items : List α) (initial : β)
    (inv : β → VeIR.Output → Prop) (body : α → β → VeIR.Emit (ForInStep β))
    (mono : ∀ item ∈ items, ∀ acc, EmitMono (inv acc) (body item acc)
      (fun status => match status with | .done result | .yield result => inv result)) :
    EmitMono (inv initial) (forIn items initial body) inv := by
  induction items generalizing initial with
  | nil =>
    intro s _ _ h run
    cases Except.ok.inj run
    exact ⟨OutputExtends.refl s, h⟩
  | cons first tail ih =>
    rw [List.forIn_cons]
    refine EmitMono.bind (mono first List.mem_cons_self initial) fun status => ?_
    cases status with
    | done value =>
      intro s _ _ h run
      cases Except.ok.inj run
      exact ⟨OutputExtends.refl s, h⟩
    | yield value => exact ih value (fun item mem => mono item (List.mem_cons_of_mem _ mem))

/-- Memory runtime emission preserves the existing functions and resume labels,
    including while iterating over an arbitrary list of memory regions. -/
theorem veir_memoryRuntime_mono (layout : MemoryLayout) (capacity : Nat) :
    EmitMono (fun _ => True) (VeIR.memoryRuntime layout capacity) (fun _ _ => True) := by
  unfold VeIR.memoryRuntime
  refine EmitMono.bind (veir_begin_mono _ _) fun _ => ?_
  split
  · exact sealBranch _ _
  · refine EmitMono.bind (sealBranch _ _) fun _ =>
      EmitMono.bind (EmitMono.forIn _ _ (fun _ _ => True) _ ?_) fun _ =>
      EmitMono.bind veir_memoryLoop_mono fun _ => EmitMono.bind (veir_emitEvent_mono _) fun _ => ?_
    · intro item _ initOffset
      rcases item with ⟨region, index⟩
      dsimp only
      exact EmitMono.bind (veir_regionDispatch_mono _ _ _ _) fun _ =>
        (pureMono _ _).weaken (fun _ h => h) (fun result _ _ => by cases result <;> trivial)
    · have getMono : EmitMono (fun _ => True) (get : VeIR.Emit VeIR.Output) (fun _ _ => True) := by
        intro s _ _ _ run
        cases Except.ok.inj run
        exact ⟨OutputExtends.refl s, trivial⟩
      exact EmitMono.bind getMono fun _ => veir_emitDispatch_mono _ _

private theorem openGepOp (base : Ref) (elem : Element) (index : Nat) : OpenEmit (VeIR.gepOp base elem index) := by
  unfold VeIR.gepOp
  split
  · exact openPure _
  · exact openThen (veir_constant_mono _ _) fun _ => openPure _

private theorem openGep (base : Ref) (elem : Element) (index : Nat) : OpenEmit (VeIR.gep base elem index) :=
  openThen (openGepOp _ _ _) fun _ => veir_inst_mono _

private theorem openNamed (name : String) (op : Op) : OpenEmit (VeIR.bindNamed name op) := veir_append_mono _

private theorem openListLoop {α β : Type} (items : List α) (initial : β)
    (body : α → β → VeIR.Emit (ForInStep β)) (mono : ∀ item acc, OpenEmit (body item acc)) :
    OpenEmit (forIn items initial body) :=
  EmitMono.forIn items initial (fun _ => OpenPoint) body
    (fun item _ acc => (mono item acc).weaken (fun _ h => h) (fun result _ h => by cases result <;> exact h))

private theorem openRangeLoop {β : Type} (range : Std.Legacy.Range) (initial : β)
    (body : Nat → β → VeIR.Emit (ForInStep β)) (mono : ∀ item acc, OpenEmit (body item acc)) :
    OpenEmit (forIn range initial body) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact openListLoop _ _ _ mono

private theorem openListMapM {α β : Type} (items : List α) (body : α → VeIR.Emit β)
    (mono : ∀ item, OpenEmit (body item)) : OpenEmit (items.mapM body) := by
  induction items with
  | nil => exact openPure _
  | cons item remaining ih =>
    rw [List.mapM_cons]
    exact openThen (mono item) fun _ => openThen ih fun _ => openPure _

/-- Initialization emission preserves previously closed blocks while extending
    the entry header and the trace-clearing loop. -/
theorem veir_header_mono (layout : MemoryLayout) (slots capacity : Nat) (start : String) :
    EmitMono (fun _ => True) (VeIR.header layout slots capacity start) (fun _ _ => True) := by
  unfold VeIR.header
  refine EmitMono.bind (veir_begin_mono _ _) fun _ => EmitMono.bind (veir_constant_mono _ _) fun _ =>
    EmitMono.bind (openNamed _ _) fun _ => EmitMono.bind (openRangeLoop _ _ _ ?_) fun _ =>
    EmitMono.bind (openNamed _ _) fun _ => EmitMono.bind openGet fun _ =>
    EmitMono.bind (openRangeLoop _ _ _ ?_) fun _ => ?_
  · intro _ _
    exact openThen (openGepOp _ _ _) fun _ => openThen (openNamed _ _) fun _ => openPure _
  · intro _ _
    exact openThen (openGepOp _ _ _) fun _ => openThen (openNamed _ _) fun _ => openPure _
  · refine EmitMono.bind (veir_constant_mono _ _) fun _ => EmitMono.bind (veir_constant_mono _ _) fun _ =>
      EmitMono.bind (openNamed _ _) fun _ => EmitMono.bind (veir_constant_mono _ _) fun _ =>
      EmitMono.bind (veir_constant_mono _ _) fun _ => EmitMono.bind (veir_constant_mono _ _) fun _ =>
      EmitMono.bind (openNamed _ _) fun _ => EmitMono.bind (openListLoop _ _ _ ?_) fun _ => ?_
    · intro item _
      rcases item with ⟨region, index⟩
      dsimp only
      refine openThen (veir_constant_mono _ _) fun _ => openThen (openNamed _ _) fun _ =>
        openThen (openRangeLoop _ _ _ ?_) fun _ => openPure _
      intro _ _
      exact openThen (openGep _ _ _) fun _ => openThen (openStore _ _ _) fun _ =>
        openThen (openGep _ _ _) fun _ => openThen (openStore _ _ _) fun _ => openPure _
    · refine EmitMono.bind (openRangeLoop _ _ _ ?_) fun _ => EmitMono.bind (sealBranch _ _) fun _ =>
        EmitMono.bind (veir_begin_mono _ _) fun _ => EmitMono.bind (openCmp _ _ _ _) fun _ =>
        EmitMono.bind (sealCond _ _ _) fun _ => EmitMono.bind (veir_begin_mono _ _) fun _ => ?_
      · intro _ _
        exact openThen (openStore _ _ _) fun _ => openPure _
      · exact sealAfterOpen (openGepDyn _ _ _) fun _ => sealAfterOpen (openStore _ _ _) fun _ =>
          sealAfterOpen (veir_constant_mono _ _) fun _ => sealAfterOpen (openBin _ _ _ _) fun _ => sealBranch _ _

/-- The return values, snapshot, and trace wire are emitted into an open block,
    extending the output without changing any closed block. -/
theorem veir_resultWire_mono (layout : MemoryLayout) (calls capacity : Nat) :
    OpenEmit (VeIR.resultWire layout calls capacity) := by
  unfold VeIR.resultWire
  refine openThen (openReadLocal _) fun _ => openThen (openListMapM _ _ (fun _ => openReadLocal _)) fun _ =>
    openThen (openListLoop _ _ _ ?_) fun _ => openThen (openReadLocal _) fun _ =>
    openThen (openListMapM _ _ ?_) fun _ => openPure _
  · intro item _
    rcases item with ⟨region, index⟩
    dsimp only
    refine openThen (openRangeLoop _ _ _ ?_) fun _ => openPure _
    intro _ _
    exact openThen (openGep _ _ _) fun _ => openThen (openLoad _ _) fun _ =>
      openThen (openGep _ _ _) fun _ => openThen (openLoad _ _) fun _ =>
      openThen (veir_constant_mono _ _) fun _ => openThen (openCmp _ _ _ _) fun _ =>
      openThen (openConvert _ _ _ _) fun _ => openThen (veir_constant_mono _ _) fun _ =>
      openThen (openSelect _ _ _ _) fun _ => openPure _
  · intro _
    exact openThen (openGep _ _ _) fun _ => openLoad _ _

/-- Cached constants refer to their exact hoisted LLVM definitions. -/
@[expose] def ConstantsDeclared (s : VeIR.Output) : Prop :=
  ∀ (bits : Nat) (n : UInt64) (ref : Ref), s.constants[(bits, n)]? = some ref →
    ∃ w : Width, w.bits = bits ∧ ref.ty = .int w ∧
      Instruction.bind ref.name (.const w (mask bits n)) ∈ s.constantDecls.toList

theorem veir_empty_constants_declared : ConstantsDeclared ({} : VeIR.Output) := by
  intro bits n ref found
  simp at found

/-- Constant allocation preserves the pool invariant, and the reference
    returned by the allocator is declared in the resulting entry code. -/
theorem veir_constant_declared (s t : VeIR.Output) (bits : Nat) (n : UInt64) (ref : Ref)
    (declared : ConstantsDeclared s) (run : (VeIR.constant n bits).run s = .ok (ref, t)) :
    ConstantsDeclared t ∧ t.constants[(bits, n)]? = some ref := by
  unfold VeIR.constant at run
  rw [StateT.run_bind, StateT.run_get] at run
  simp only [pure, Except.pure, bind, Except.bind] at run
  cases lookup : s.constants[(bits, n)]? with
  | some existing =>
    rw [lookup] at run
    cases Except.ok.inj run
    exact ⟨declared, lookup⟩
  | none =>
    rw [lookup] at run
    cases checked : Width.checked bits with
    | error msg => rw [checked] at run; cases run
    | ok w =>
      have widthEq : w.bits = bits := by
        unfold Width.checked at checked
        split at checked <;> try contradiction
        split at checked <;> try contradiction
        cases Except.ok.inj checked
        rfl
      rw [checked] at run
      let name := "%" ++ s!"k{s.nextName}"
      let instr := Instruction.bind name (.const w (mask bits n))
      let newRef := VeIR.intRef name w
      let pool := s.constants.insert (bits, n) newRef
      let ds := s.constantDecls.push instr
      change Except.ok (newRef, {s with nextName := s.nextName + 1, constants := pool, constantDecls := ds}) = _ at run
      obtain ⟨refEq, stateEq⟩ := Prod.mk.inj (Except.ok.inj run)
      rw [← refEq, ← stateEq]
      change ConstantsDeclared _ ∧ pool[(bits, n)]? = some newRef
      refine ⟨?_, by simp [pool]⟩
      intro j payload dst present
      change pool[(j, payload)]? = some dst at present
      change ∃ width : Width, width.bits = j ∧ dst.ty = .int width ∧
        Instruction.bind dst.name (.const width (mask j payload)) ∈ ds.toList
      by_cases same : (bits, n) = (j, payload)
      · cases Prod.mk.inj same with
        | intro left right =>
          subst j
          subst payload
          have eq : newRef = dst := Option.some.inj (by simpa [pool] using present)
          subst dst
          exact ⟨w, widthEq, rfl, by simp [ds, instr, newRef, VeIR.intRef]⟩
      · have prior : s.constants[(j, payload)]? = some dst := by
          simpa [pool, Std.HashMap.getElem?_insert, same] using present
        obtain ⟨width, widthEq, typed, before⟩ := declared j payload dst prior
        exact ⟨width, widthEq, typed, by simp [ds, before]⟩

end Silmaril.Proofs.Machine.BNIL.VeIRSound
