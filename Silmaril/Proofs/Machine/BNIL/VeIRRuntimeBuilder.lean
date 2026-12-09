module

public import Silmaril.Proofs.Machine.BNIL.VeIRRuntimeHeader
import all Silmaril.Proofs.Machine.BNIL.VeIRBuilder
import all Silmaril.Proofs.Machine.BNIL.VeIRCFG
import all Silmaril.Proofs.Machine.BNIL.VeIRSimulation

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

/-- Every declaration in the hoisted pool is an integer constant with the
    prefix used by the constant allocator. -/
def RuntimeConstantForms (s : VeIR.Output) : Prop :=
  ∀ instr ∈ s.constantDecls.toList,
    ∃ (suffix : String) (w : Width) (v : UInt64), instr = .bind ("%k" ++ suffix) (.const w v)

/-- Information sufficient to transport a constant reference across builder
    phases, including through recursive expansion of call sites. -/
structure RuntimeBuilderExtends (before after : VeIR.Output) : Prop where
  firstLocalSlot : after.firstLocalSlot = before.firstLocalSlot
  nextSlot : before.nextSlot ≤ after.nextSlot
  blocksSize : before.blocks.size ≤ after.blocks.size
  decls : before.constantDecls.toList <+: after.constantDecls.toList
  cache : ∀ (key : Nat × UInt64) (ref : Ref), before.constants[key]? = some ref → after.constants[key]? = some ref
  declared : ConstantsDeclared before → ConstantsDeclared after
  forms : RuntimeConstantForms before → RuntimeConstantForms after

theorem RuntimeBuilderExtends.refl (s : VeIR.Output) : RuntimeBuilderExtends s s :=
  ⟨rfl, Nat.le_refl _, Nat.le_refl _, List.prefix_rfl, fun _ _ h => h, id, id⟩

theorem RuntimeBuilderExtends.trans {a b c : VeIR.Output} (ab : RuntimeBuilderExtends a b)
    (bc : RuntimeBuilderExtends b c) : RuntimeBuilderExtends a c :=
  ⟨bc.firstLocalSlot.trans ab.firstLocalSlot, Nat.le_trans ab.nextSlot bc.nextSlot, Nat.le_trans ab.blocksSize bc.blocksSize, ab.decls.trans bc.decls,
    fun key ref h => bc.cache key ref (ab.cache key ref h), bc.declared ∘ ab.declared, bc.forms ∘ ab.forms⟩

private def BuilderEffect {α : Type} (action : VeIR.Emit α) : Prop :=
  ∀ s x t, action.run s = .ok (x, t) → RuntimeBuilderExtends s t

private theorem effectBind {α β : Type} {a : VeIR.Emit α} {b : α → VeIR.Emit β}
    (h : BuilderEffect a) (k : ∀ x, BuilderEffect (b x)) : BuilderEffect (a >>= b) := by
  intro s x t run
  rw [StateT.run_bind] at run
  obtain ⟨⟨y, mid⟩, first, last⟩ := veir_except_bind_ok run
  exact (h _ _ _ first).trans (k y _ _ _ last)

private theorem effectPure {α : Type} (x : α) : BuilderEffect (pure x) := by
  intro s _ _ run
  cases Except.ok.inj run
  exact ⟨rfl, Nat.le_refl _, Nat.le_refl _, List.prefix_rfl, fun _ _ h => h, id, id⟩

private theorem effectGet : BuilderEffect (get : VeIR.Emit VeIR.Output) := by
  intro s _ _ run
  cases Except.ok.inj run
  exact ⟨rfl, Nat.le_refl _, Nat.le_refl _, List.prefix_rfl, fun _ _ h => h, id, id⟩

private theorem effectLift {α : Type} (action : Except String α) : BuilderEffect (liftM action) := by
  intro s _ _ run
  cases action with
  | error => cases run
  | ok => cases Except.ok.inj run; exact .refl s

private theorem effectModify (f : VeIR.Output → VeIR.Output) (h : ∀ s, RuntimeBuilderExtends s (f s)) :
    BuilderEffect (modify f) := by
  intro s _ _ run
  cases Except.ok.inj run
  exact h _

private theorem effectForIn {α β : Type} (items : List α) (acc : β) (body : α → β → VeIR.Emit (ForInStep β))
    (h : ∀ a ∈ items, ∀ b, BuilderEffect (body a b)) : BuilderEffect (forIn items acc body) := by
  induction items generalizing acc with
  | nil => exact effectPure _
  | cons first rest ih =>
    rw [List.forIn_cons]
    refine effectBind (h first List.mem_cons_self acc) fun result => ?_
    cases result with
    | done => exact effectPure _
    | yield a => exact ih a (fun item member => h item (List.mem_cons_of_mem _ member))

private theorem effectRange {β : Type} (range : Std.Legacy.Range) (acc : β)
    (body : Nat → β → VeIR.Emit (ForInStep β)) (h : ∀ i b, BuilderEffect (body i b)) :
    BuilderEffect (forIn range acc body) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact effectForIn _ _ _ (fun i _ => h i)

private theorem effectArray {α β : Type} (items : Array α) (acc : β)
    (body : α → β → VeIR.Emit (ForInStep β)) (h : ∀ i b, BuilderEffect (body i b)) :
    BuilderEffect (forIn items acc body) := by
  rw [← Array.forIn_toList]
  exact effectForIn _ _ _ (fun i _ => h i)

private theorem effectMap {α β : Type} (items : List α) (f : α → VeIR.Emit β)
    (h : ∀ x, BuilderEffect (f x)) : BuilderEffect (items.mapM f) := by
  induction items with
  | nil => exact effectPure _
  | cons head tail ih =>
    rw [List.mapM_cons]
    exact effectBind (h head) fun _ => effectBind ih fun _ => effectPure _

private theorem effectFresh (tag : String) : BuilderEffect (VeIR.fresh tag) := by
  intro s _ _ run
  cases Except.ok.inj run
  exact ⟨rfl, Nat.le_refl _, Nat.le_refl _, List.prefix_rfl, fun _ _ h => h, id, id⟩

private theorem effectBegin (label : String) (args : List Ref) : BuilderEffect (VeIR.begin label args) := by
  intro s _ _ run
  cases Except.ok.inj run
  exact ⟨rfl, Nat.le_refl _, by simp, List.prefix_rfl, fun _ _ h => h, id, id⟩

private theorem effectInst (op : Op) : BuilderEffect (VeIR.inst op) := by
  intro s _ _ run
  rw [veir_inst] at run
  cases Except.ok.inj run
  exact ⟨rfl, Nat.le_refl _, by simp, List.prefix_rfl, fun _ _ h => h, id, id⟩

private theorem effectAdd (instr : Instruction) : BuilderEffect (VeIR.addInstruction instr) :=
  effectModify _ fun _ => ⟨rfl, Nat.le_refl _, by simp, List.prefix_rfl, fun _ _ h => h, id, id⟩

private theorem effectTerminate (term : Terminator) : BuilderEffect (VeIR.terminate term) :=
  effectModify _ fun _ => ⟨rfl, Nat.le_refl _, by simp, List.prefix_rfl, fun _ _ h => h, id, id⟩

private theorem effectReserve (size : Nat) : BuilderEffect (VeIR.reserveLocals size) := by
  intro s _ _ run
  cases Except.ok.inj run
  exact {RuntimeBuilderExtends.refl s with nextSlot := Nat.le_add_right _ _}

private theorem effectConstant (n : UInt64) (bits : Nat) : BuilderEffect (VeIR.constant n bits) := by
  intro s r t run
  have declared : ConstantsDeclared s → ConstantsDeclared t := fun h => (veir_constant_declared _ _ _ _ _ h run).1
  unfold VeIR.constant at run
  rw [StateT.run_bind, StateT.run_get] at run
  simp only [pure, Except.pure, bind, Except.bind] at run
  cases hit : s.constants[(bits, n)]? with
  | some _ =>
    rw [hit] at run
    cases Except.ok.inj run
    exact ⟨rfl, Nat.le_refl _, Nat.le_refl _, List.prefix_rfl, fun _ _ h => h, id, id⟩
  | none =>
    rw [hit] at run
    cases checked : Width.checked bits with
    | error => rw [checked] at run; cases run
    | ok w =>
      rw [checked] at run
      cases Except.ok.inj run
      let instr := Instruction.bind ("%" ++ s!"k{s.nextName}") (.const w (mask bits n))
      refine ⟨rfl, Nat.le_refl _, Nat.le_refl _, ⟨[instr], (Array.toList_push).symm⟩, ?_, declared, ?_⟩
      · intro key ref found
        have ne : (bits, n) ≠ key := by
          intro same
          rw [← same, hit] at found
          cases found
        simpa [Std.HashMap.getElem?_insert, ne] using found
      · intro before instr member
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at member
        rcases member with member | rfl
        · exact before instr member
        · refine ⟨toString s.nextName, w, mask bits n, ?_⟩
          change Instruction.bind ("%" ++ ("k" ++ toString s.nextName)) _ =
            Instruction.bind (("%" ++ "k") ++ toString s.nextName) _
          rw [String.append_assoc]

private theorem effectWriteLocal (slot : Nat) (ref : Ref) : BuilderEffect (VeIR.writeLocal slot ref) := by
  unfold VeIR.writeLocal VeIR.store
  refine effectBind (effectAdd _) fun _ => effectBind effectGet fun _ => ?_
  split
  · exact effectBind (effectConstant _ _) fun _ => effectBind (effectAdd _) fun _ => effectModify _ fun _ => ⟨rfl, Nat.le_refl _, Nat.le_refl _, List.prefix_rfl, fun _ _ h => h, id, id⟩
  · exact effectModify _ fun _ => ⟨rfl, Nat.le_refl _, Nat.le_refl _, List.prefix_rfl, fun _ _ h => h, id, id⟩

private theorem effectBin (op : BinOp) (a b : Ref) (w : Nat) : BuilderEffect (VeIR.bin op a b w) :=
  effectBind (effectLift _) fun _ => effectInst _

private theorem effectCmp (op : Pred) (a b : Ref) (w : Nat) : BuilderEffect (VeIR.cmp op a b w) :=
  effectBind (effectLift _) fun _ => effectInst _

private theorem effectSelect (c a b : Ref) (w : Nat) : BuilderEffect (VeIR.select c a b w) :=
  effectBind (effectLift _) fun _ => effectInst _

private theorem effectConvert (r : Ref) (src dst : Nat) (signed : Bool) : BuilderEffect (VeIR.convert r src dst signed) := by
  unfold VeIR.convert
  split
  · exact effectPure _
  · exact effectBind (effectLift _) fun _ => effectBind (effectLift _) fun _ => effectInst _

private theorem effectInitialized (ref : Ref) : BuilderEffect (VeIR.requireInitialized ref) := by
  unfold VeIR.requireInitialized
  exact effectBind (effectInst _) fun _ => effectBind (effectConstant _ _) fun _ =>
    effectBind (effectCmp _ _ _ _) fun _ => effectBind (effectFresh _) fun _ =>
    effectBind (effectTerminate _) fun _ => effectBegin _ _

private theorem effectReadLocal (slot : Nat) : BuilderEffect (VeIR.readLocal slot) := by
  unfold VeIR.readLocal
  refine effectBind effectGet fun _ => ?_
  split
  · exact effectPure _
  · refine effectBind effectGet fun _ => ?_
    have tail : BuilderEffect (do
        let value ← VeIR.load (VeIR.ptrRef s!"%slot{slot}")
        modify fun s => {s with localValues := s.localValues.insert slot value}
        return value) :=
      effectBind (effectInst _) fun _ => effectBind (effectModify _ fun _ => ⟨rfl, Nat.le_refl _, Nat.le_refl _, List.prefix_rfl, fun _ _ h => h, id, id⟩) fun _ => effectPure _
    split
    · exact effectBind effectGet fun _ => effectBind (effectInitialized _) fun _ =>
        effectBind (effectModify _ fun _ => ⟨rfl, Nat.le_refl _, Nat.le_refl _, List.prefix_rfl, fun _ _ h => h, id, id⟩) fun _ => tail
    · exact tail

private theorem effectGepOp (base : Ref) (elem : Element) (i : Nat) : BuilderEffect (VeIR.gepOp base elem i) := by
  unfold VeIR.gepOp
  split
  · exact effectPure _
  · exact effectBind (effectConstant _ _) fun _ => effectPure _

private theorem effectThrow {α : Type} (err : String) : BuilderEffect (throw err : VeIR.Emit α) := by
  intro _ _ _ ran
  cases ran

-- Run the compositional proof on the visible monadic spine. Recursive
-- lowering and mutations that allocate locals use explicit lemmas above.
private theorem effectLit (n : Nat) : BuilderEffect (VeIR.lit n) := effectConstant _ _
private theorem effectBranch (label : String) (args : List Ref) : BuilderEffect (VeIR.branch label args) := effectTerminate _
private theorem effectCond (ref : Ref) (yes no : String) : BuilderEffect (VeIR.condBranch ref yes no) := effectTerminate _
private theorem effectLoad (ptr : Ref) (elem : Element) : BuilderEffect (VeIR.load ptr elem) := effectInst _
private theorem effectStoreWord (word ptr : Ref) (elem : Element) : BuilderEffect (VeIR.store word ptr elem) := effectAdd _
private theorem effectGepDyn (ptr : Ref) (elem : Element) (offset : Ref) : BuilderEffect (VeIR.gepDyn ptr elem offset) := effectInst _

local macro "builder_core" : tactic => `(tactic|
  first
  | assumption
  | apply effectForIn
  | apply effectRange
  | apply effectArray
  | apply effectMap
  | apply effectPure
  | apply effectGet
  | apply effectLift
  | apply effectConstant
  | apply effectBegin
  | apply effectFresh
  | apply effectInst
  | apply effectAdd
  | apply effectTerminate
  | apply effectReserve
  | apply effectWriteLocal
  | apply effectReadLocal
  | apply effectBin
  | apply effectCmp
  | apply effectSelect
  | apply effectConvert
  | apply effectGepOp
  | apply effectInitialized
  | apply effectThrow
  | apply effectLit
  | apply effectBranch
  | apply effectCond
  | apply effectLoad
  | apply effectStoreWord
  | apply effectGepDyn
  | exact effectModify _ (fun _ => ⟨rfl, Nat.le_refl _, Nat.le_refl _, List.prefix_rfl, fun _ _ h => h, id, id⟩)
  | apply effectBind)

local macro "builder_step" : tactic => `(tactic| first | with_reducible builder_core | with_reducible intro _ | split | dsimp only)

private theorem effectEmitShift (op : BinOp) (w rw : Nat) (a b : Ref) : BuilderEffect (VeIR.emitShift op w rw a b) := by
  unfold VeIR.emitShift
  repeat' builder_step

private theorem effectExpression (base : Nat) (e : Expr) : BuilderEffect (VeIR.expression base e) := by
  induction e <;> rw [VeIR.expression] <;> repeat' first | with_reducible apply effectEmitShift | builder_step

private theorem effectWord (base : Nat) (e : Expr) : BuilderEffect (VeIR.word base e) :=
  effectBind (effectExpression _ _) fun _ => effectConvert _ _ _ _

private theorem effectCondition (base : Nat) (e : Expr) : BuilderEffect (VeIR.condition base e) := by
  unfold VeIR.condition
  repeat' first | with_reducible apply effectExpression | builder_step

private theorem effectMemory (dst : Option Nat) (width : Nat) (endian : Endian) (address data : Ref) :
    BuilderEffect (VeIR.emitMemory dst width endian address data) := by
  unfold VeIR.emitMemory
  refine effectBind (effectFresh _) fun join => ?_
  intro s r t run
  rw [StateT.run_bind, StateT.run_get] at run
  simp only [pure_bind] at run
  rw [StateT.run_bind, StateT.run_set] at run
  simp only [pure_bind] at run
  let mid : VeIR.Output := {s with resumes := s.resumes.push join}
  have rest : BuilderEffect (do
      let w ← VeIR.lit width
      let le ← VeIR.lit (if endian == .little then 1 else 0)
      let op ← VeIR.lit (if dst.isSome then 0 else 1)
      let resume ← VeIR.lit s.resumes.size
      VeIR.branch "access" [address, data, w, le, op, resume]
      VeIR.begin join
      if let some slot := dst then VeIR.writeLocal slot (← VeIR.readLocal VeIR.memoryResultSlot)) := by
    repeat' builder_step
  have frame : RuntimeBuilderExtends s mid := ⟨rfl, Nat.le_refl _, Nat.le_refl _, List.prefix_rfl, fun _ _ h => h, id, id⟩
  exact frame.trans (rest mid r t run)

private theorem effectStore (base width : Nat) (endian : Endian) (address data : Expr) :
    BuilderEffect (VeIR.emitStore base width endian address data) := by
  unfold VeIR.emitStore
  repeat' first | with_reducible apply effectWord | with_reducible apply effectMemory | builder_step

private theorem effectEdge (site : String) (fn : Function) (base prev target : Nat) :
    BuilderEffect (VeIR.edge site fn base prev target) := by
  unfold VeIR.edge
  repeat' builder_step

private theorem effectEnter (activation : VeIR.Instance) (args : List Ref) : BuilderEffect (VeIR.enter activation args) := by
  unfold VeIR.enter
  repeat' builder_step

set_option maxHeartbeats 1000000 in
private theorem effectActivation (p : Program) (fuel id result : Nat) (ret : String) (ancestors : List Nat) :
    BuilderEffect (VeIR.lowerActivation p id result ret ancestors fuel) := by
  induction fuel generalizing id result ret ancestors with
  | zero => exact effectThrow _
  | succ fuel ih =>
    rw [VeIR.lowerActivation]
    repeat' first | with_reducible apply ih | with_reducible apply effectWord | with_reducible apply effectCondition | with_reducible apply effectMemory |
      apply effectStore | with_reducible apply effectEdge | with_reducible apply effectEnter | builder_step

private theorem effectRegion (region : MemRegion) (i offset : Nat) (next : String) :
    BuilderEffect (VeIR.regionDispatch region i offset next) := by
  unfold VeIR.regionDispatch
  repeat' builder_step

private theorem effectByteLoop : BuilderEffect VeIR.memoryLoop := by
  unfold VeIR.memoryLoop VeIR.isNonzero
  repeat' builder_step

private theorem effectEvent (capacity : Nat) : BuilderEffect (VeIR.emitEvent capacity) := by
  unfold VeIR.emitEvent VeIR.isNonzero
  repeat' builder_step

private theorem effectDispatch (label : String) (tree : VeIR.Dispatch) : BuilderEffect (VeIR.emitDispatch label tree) := by
  intro s _ _ ran
  cases Except.ok.inj ran
  exact ⟨rfl, Nat.le_refl _, by simp, List.prefix_rfl, fun _ _ h => h, id, id⟩

private theorem effectMemoryRuntime (layout : MemoryLayout) (capacity : Nat) :
    BuilderEffect (VeIR.memoryRuntime layout capacity) := by
  unfold VeIR.memoryRuntime VeIR.dispatchTree
  repeat' first | with_reducible apply effectRegion | with_reducible apply effectByteLoop | with_reducible apply effectEvent | with_reducible apply effectDispatch | builder_step

private theorem effectResultWire (layout : MemoryLayout) (calls cap : Nat) :
    BuilderEffect (VeIR.resultWire layout calls cap) := by
  unfold VeIR.resultWire VeIR.gep
  repeat' builder_step

/-- Invocation lowering and the runtime blocks preserve hoisted constants
    and the boundary between reserved and activation-local slots. -/
theorem veir_runtime_builder_extends (p : Program) (layout : MemoryLayout) (calls : List Invocation) (cap : Nat)
    (before after : VeIR.Output) (refs : List Ref)
    (ran : (VeIR.runtime p layout calls cap).run before = .ok (refs, after)) :
    RuntimeBuilderExtends before after := by
  refine (show BuilderEffect (VeIR.runtime p layout calls cap) from ?_) _ _ _ ran
  unfold VeIR.runtime VeIR.lowerFunction
  repeat' first | with_reducible apply effectActivation | with_reducible apply effectEnter | with_reducible apply effectMemoryRuntime | with_reducible apply effectResultWire | builder_step

/-- The header adds its literals to the existing pool and keeps all body
    constants and slot reservations live in the assembled entry prefix. -/
theorem veir_header_builder_extends (layout : MemoryLayout) (slots cap : Nat) (start : String)
    (before after : VeIR.Output) (ran : (VeIR.header layout slots cap start).run before = .ok ((), after)) :
    RuntimeBuilderExtends before after := by
  refine (show BuilderEffect (VeIR.header layout slots cap start) from ?_) _ _ _ ran
  unfold VeIR.header VeIR.gep VeIR.bindNamed
  repeat' builder_step

private structure CursorEffect (first : Nat) {α : Type} (action : VeIR.Emit α) : Prop where
  pool : BuilderEffect action
  point : ∀ s x t, s.firstLocalSlot = first → action.run s = .ok (x, t) → t.point = s.point

private theorem cursorBind {first : Nat} {α β : Type} {a : VeIR.Emit α} {b : α → VeIR.Emit β}
    (h : CursorEffect first a) (k : ∀ x, CursorEffect first (b x)) : CursorEffect first (a >>= b) := by
  refine ⟨effectBind h.pool (fun x => (k x).pool), ?_⟩
  intro s x t firstAt run
  rw [StateT.run_bind] at run
  obtain ⟨⟨y, mid⟩, firstRun, lastRun⟩ := veir_except_bind_ok run
  exact ((k y).point _ _ _ ((h.pool _ _ _ firstRun).firstLocalSlot.trans firstAt) lastRun).trans
    (h.point _ _ _ firstAt firstRun)

private theorem cursorConst (first : Nat) (value : UInt64) (w : Nat) : CursorEffect first (VeIR.constant value w) :=
  ⟨effectConstant value w, fun s r t _ run => (veir_constant_blocks s t value w r run).2⟩

private theorem cursorInst (first : Nat) (op : Op) : CursorEffect first (VeIR.inst op) := by
  refine ⟨effectInst op, ?_⟩
  intro s _ _ _ run
  rw [veir_inst] at run
  cases Except.ok.inj run
  rfl

private theorem cursorPure (first : Nat) {α : Type} (x : α) : CursorEffect first (pure x) := by
  refine ⟨effectPure x, ?_⟩
  intro _ _ _ _ run
  cases Except.ok.inj run
  rfl

private theorem cursorRead (first slot : Nat) (reserved : slot < first) : CursorEffect first (VeIR.readLocal slot) := by
  refine ⟨effectReadLocal slot, ?_⟩
  intro s r t haveFirst run
  unfold VeIR.readLocal at run
  rw [StateT.run_bind, StateT.run_get] at run
  simp only [pure_bind] at run
  split at run
  · cases Except.ok.inj run
    rfl
  · rw [StateT.run_bind, StateT.run_get] at run
    simp only [pure_bind, haveFirst, Nat.not_le_of_lt reserved, ge_iff_le, ite_false] at run
    rw [StateT.run_bind] at run
    obtain ⟨⟨ref, mid⟩, ld, rest⟩ := veir_except_bind_ok run
    have same := (cursorInst first (.load .i64 (VeIR.ptrRef s!"%slot{slot}"))).point s ref mid haveFirst ld
    cases Except.ok.inj rest
    exact same

private theorem cursorGep (first : Nat) (ptr : Ref) (e : Element) (i : Nat) : CursorEffect first (VeIR.gep ptr e i) := by
  unfold VeIR.gep VeIR.gepOp
  split
  · exact cursorBind (cursorPure _ _) fun op => cursorInst _ op
  · exact cursorBind (cursorBind (cursorConst _ _ _) fun _ => cursorPure _ _) fun op => cursorInst _ op

private theorem cursorFor {first : Nat} {α β : Type} (items : List α) (acc : β) (body : α → β → VeIR.Emit (ForInStep β))
    (h : ∀ i ∈ items, ∀ b, CursorEffect first (body i b)) : CursorEffect first (forIn items acc body) := by
  induction items generalizing acc with
  | nil => exact cursorPure _ _
  | cons i rest ih =>
    rw [List.forIn_cons]
    refine cursorBind (h i List.mem_cons_self acc) fun r => ?_
    cases r with
    | done => exact cursorPure _ _
    | yield b => exact ih b (fun item mem => h item (List.mem_cons_of_mem _ mem))

private theorem cursorRange {first : Nat} {β : Type} (range : Std.Legacy.Range) (acc : β)
    (body : Nat → β → VeIR.Emit (ForInStep β)) (h : ∀ i b, CursorEffect first (body i b)) :
    CursorEffect first (forIn range acc body) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact cursorFor _ _ _ (fun i _ => h i)

private theorem cursorMap {first : Nat} {α β : Type} (items : List α) (f : α → VeIR.Emit β)
    (h : ∀ x ∈ items, CursorEffect first (f x)) : CursorEffect first (items.mapM f) := by
  induction items with
  | nil => exact cursorPure _ _
  | cons head tail ih =>
    rw [List.mapM_cons]
    exact cursorBind (h head List.mem_cons_self) fun _ =>
      cursorBind (ih (fun item mem => h item (List.mem_cons_of_mem _ mem))) fun _ => cursorPure _ _

private theorem cursorSnapshot (first : Nat) (region : Nat) (off : Nat) (bytes : Array Ref) :
    CursorEffect first (do
      let value ← VeIR.load (← VeIR.gep (VeIR.ptrRef s!"%r{region}") .i8 off) .i8
      let initialized ← VeIR.load (← VeIR.gep (VeIR.ptrRef "%byte_init") .i8 bytes.size) .i8
      let present ← VeIR.cmp .eq initialized (← VeIR.constant 1 8) 8
      return ForInStep.yield (bytes.push (← VeIR.select present (← VeIR.convert value 8 64) (← VeIR.lit 256)))) := by
  refine cursorBind (cursorGep _ _ _ _) fun _ => cursorBind (cursorInst _ _) fun value =>
    cursorBind (cursorGep _ _ _ _) fun _ => cursorBind (cursorInst _ _) fun initialized =>
    cursorBind (cursorConst _ _ _) fun one => ?_
  change CursorEffect _ (do
    let present ← VeIR.inst (.icmp .eq w8 initialized one)
    let value ← VeIR.inst (.zext w8 w64 value)
    let missing ← VeIR.constant 256 64
    let word ← VeIR.inst (.select present value missing w64)
    pure (ForInStep.yield (bytes.push word)))
  exact cursorBind (cursorInst _ _) fun _ => cursorBind (cursorInst _ _) fun _ => cursorBind (cursorConst _ _ _) fun _ =>
    cursorBind (cursorInst _ _) fun _ => cursorPure _ _

/-- All `resultWire` reads are reserved slots or fixed allocation offsets,
    so the final `.ret` closes the same `finish` block that was opened. -/
theorem veir_resultWire_point (layout : MemoryLayout) (calls cap : Nat) (before after : VeIR.Output) (refs : List Ref)
    (reserved : VeIR.firstReturnSlot + calls ≤ before.firstLocalSlot)
    (ran : (VeIR.resultWire layout calls cap).run before = .ok (refs, after)) : after.point = before.point := by
  refine (show CursorEffect before.firstLocalSlot (VeIR.resultWire layout calls cap) from ?_).point _ _ _ rfl ran
  unfold VeIR.resultWire
  have seats : VeIR.trapSlot < VeIR.firstReturnSlot ∧ VeIR.traceCountSlot < VeIR.firstReturnSlot := by decide
  refine cursorBind (cursorRead _ _ (by omega)) fun _ => cursorBind (cursorMap _ _ ?_) fun _ =>
    cursorBind (cursorFor _ _ _ ?_) fun _ => cursorBind (cursorRead _ _ (by omega)) fun _ =>
    cursorBind (cursorMap _ _ ?_) fun _ => cursorPure _ _
  · intro i mem
    have bound := List.mem_range.mp mem
    exact cursorRead _ _ (by omega)
  · intro item _ acc
    obtain ⟨r, i⟩ := item
    dsimp only
    refine cursorBind (cursorRange _ _ _ ?_) fun _ => cursorPure _ _
    intro off bytes
    exact cursorSnapshot _ i off bytes
  · intro i _
    exact cursorBind (cursorGep _ _ _ i) fun _ => cursorInst _ _

/-- Successful lowering exposes the two builder runs and all of the
    checked numeric bounds, before assembling the actual module. -/
theorem veir_lower_parts (p : Program) (layout : MemoryLayout) (calls : List Invocation) (cap : Nat)
    (m : VeIRModule) (lowered : VeIR.lower p layout calls cap = .ok m) :
    ∃ refs body setup,
      layout.valid = true ∧ layout.totalSize < 2^63 ∧ cap * 3 < 2^60 ∧ calls.length < 2^55 ∧
      p.validate = .ok () ∧ body.nextSlot < 2^60 ∧ body.resumes.size < 2^64 ∧
      (VeIR.runtime p layout calls cap).run
        {firstLocalSlot := VeIR.firstReturnSlot + calls.length, nextSlot := VeIR.firstReturnSlot + calls.length} = .ok (refs, body) ∧
      (VeIR.header layout body.nextSlot cap (if calls.isEmpty then "finish" else "invoke0")).run
        {body with blocks := #[], localValues := {}} = .ok ((), setup) ∧
      VeIR.finishModule setup body refs.length = .ok m ∧ m.returnCount = refs.length := by
  unfold VeIR.lower at lowered
  by_cases valid : layout.valid = true
  · simp only [valid, ite_true] at lowered
    by_cases fits : (decide (layout.totalSize < 2 ^ 63) && decide (cap * 3 < 2 ^ 60) &&
        decide (calls.length < 2 ^ 55)) = true
    · simp only [fits, ite_true] at lowered
      obtain ⟨validProgram, validated, todo⟩ := veir_except_bind_ok lowered
      cases validProgram
      obtain ⟨⟨refs, body⟩, runtime, todo⟩ := veir_except_bind_ok todo
      by_cases small : (decide (body.nextSlot < 2 ^ 60) && decide (body.resumes.size < 2 ^ 64)) = true
      · simp only [small, ite_true] at todo
        obtain ⟨⟨_, setup⟩, header, finished⟩ := veir_except_bind_ok todo
        have arity : m.returnCount = refs.length := by
          unfold VeIR.finishModule at finished
          obtain ⟨_, _, rest⟩ := veir_except_bind_ok finished
          obtain ⟨_, _, rest⟩ := veir_except_bind_ok rest
          obtain ⟨_, _, closed⟩ := veir_except_bind_ok rest
          exact (congrArg VeIRModule.returnCount (Except.ok.inj closed)).symm
        simp only [Bool.and_eq_true, decide_eq_true_eq] at fits small
        exact ⟨refs, body, setup, valid, fits.1.1, fits.1.2, fits.2, validated, small.1, small.2, runtime, header, finished, arity⟩
      · simp only [small] at todo
        cases todo
    · simp only [fits] at lowered
      cases lowered
  · simp only [valid] at lowered
    cases lowered

private theorem effectApplied {α : Type} {action : VeIR.Emit α} {s t : VeIR.Output} {r : α}
    (run : action.run s = .ok (r, t)) (eff : BuilderEffect action) : RuntimeBuilderExtends s t := eff _ _ _ run

private theorem headerNonempty (layout : MemoryLayout) (slots cap : Nat) (start : String) (s t : VeIR.Output)
    (header : (VeIR.header layout slots cap start).run s = .ok ((), t)) : 0 < t.blocks.size := by
  unfold VeIR.header at header
  rw [StateT.run_bind] at header
  obtain ⟨⟨_, mid⟩, begun, remaining⟩ := veir_except_bind_ok header
  have ext : RuntimeBuilderExtends mid t := by
    refine effectApplied remaining ?_
    unfold VeIR.gep VeIR.bindNamed
    repeat' builder_step
  have h : mid.blocks.size = s.blocks.size+1 := by
    cases Except.ok.inj begun
    simp
  have ample := ext.blocksSize
  omega

private def trapEmit : VeIR.Emit Unit := do
  VeIR.begin "trap"
  VeIR.writeLocal VeIR.trapSlot (← VeIR.lit 1)
  VeIR.branch "finish"

private def finishEmit (layout : MemoryLayout) (calls cap : Nat) : VeIR.Emit (List Ref) := do
  VeIR.begin "finish"
  let results ← VeIR.resultWire layout calls cap
  VeIR.terminate (.ret results)
  return results

/-- The runtime epilogue retains the exact closed trap block, and the
    actual `resultWire` run starts at a fresh, uncached finish block. -/
private theorem runtimeExitParts (p : Program) (layout : MemoryLayout) (calls : List Invocation) (cap : Nat)
    (initial body : VeIR.Output) (refs : List Ref)
    (run : (VeIR.runtime p layout calls cap).run initial = .ok (refs, body)) :
    ∃ beforeTrap afterTrap cut beforeFinish afterFinish,
      RuntimeBuilderExtends initial beforeTrap ∧
      trapEmit.run beforeTrap = .ok ((), afterTrap) ∧
      RuntimeBuilderExtends afterTrap cut ∧ OutputExtends afterTrap cut ∧
      (if afterTrap.resumes.isEmpty then cut = afterTrap
        else (VeIR.memoryRuntime layout cap).run afterTrap = .ok ((), cut)) ∧
      (VeIR.begin "finish").run cut = .ok ((), beforeFinish) ∧
      (VeIR.resultWire layout calls.length cap).run beforeFinish = .ok (refs, afterFinish) ∧
      (VeIR.terminate (.ret refs)).run afterFinish = .ok ((), body) := by
  unfold VeIR.runtime at run
  rw [StateT.run_bind] at run
  obtain ⟨⟨_, beforeTrap⟩, invoked, rest⟩ := veir_except_bind_ok run
  have prefixExt : RuntimeBuilderExtends initial beforeTrap := by
    refine effectApplied invoked ?_
    unfold VeIR.lowerFunction
    repeat' first | with_reducible apply effectActivation | with_reducible apply effectEnter | builder_step
  have epilogue : ((trapEmit >>= fun _ => do
      let state ← get
      unless state.resumes.isEmpty do VeIR.memoryRuntime layout cap
      finishEmit layout calls.length cap).run beforeTrap) = .ok (refs, body) := by
    simpa only [trapEmit, finishEmit, bind_assoc] using rest
  rw [StateT.run_bind] at epilogue
  obtain ⟨⟨_, afterTrap⟩, emittedTrap, after⟩ := veir_except_bind_ok epilogue
  have tail : ∃ cut, RuntimeBuilderExtends afterTrap cut ∧ OutputExtends afterTrap cut ∧
      (if afterTrap.resumes.isEmpty then cut = afterTrap
        else (VeIR.memoryRuntime layout cap).run afterTrap = .ok ((), cut)) ∧
      (finishEmit layout calls.length cap).run cut = .ok (refs, body) := by
    rw [StateT.run_bind, StateT.run_get] at after
    simp only [pure_bind] at after
    by_cases empty : afterTrap.resumes.isEmpty = true
    · simp only [empty, ite_true] at after
      exact ⟨afterTrap, .refl _, .refl _, by simp [empty], after⟩
    · simp only [empty, Bool.false_eq_true, ite_false] at after
      rw [StateT.run_bind] at after
      obtain ⟨⟨_, cut⟩, memory, final⟩ := veir_except_bind_ok after
      exact ⟨cut, effectMemoryRuntime layout cap _ _ _ memory,
        (veir_memoryRuntime_mono layout cap _ _ _ trivial memory).1, by simpa only [empty, Bool.false_eq_true, ite_false] using memory, final⟩
  obtain ⟨cut, cutExt, cutOutput, memRuntime, finish⟩ := tail
  unfold finishEmit at finish
  rw [StateT.run_bind] at finish
  obtain ⟨⟨_, beforeFinish⟩, begun, finish⟩ := veir_except_bind_ok finish
  rw [StateT.run_bind] at finish
  obtain ⟨⟨ret, afterFinish⟩, snapshot, finish⟩ := veir_except_bind_ok finish
  rw [StateT.run_bind] at finish
  obtain ⟨⟨_, last⟩, terminated, returned⟩ := veir_except_bind_ok finish
  cases Except.ok.inj returned
  exact ⟨beforeTrap, afterTrap, cut, beforeFinish, afterFinish, prefixExt, emittedTrap, cutExt, cutOutput, memRuntime,
    begun, snapshot, terminated⟩

/-- Certificate for the two exits, obtained from the same body and constant
    pool used by the assembler. -/
structure RuntimeExitCode (layout : MemoryLayout) (calls cap : Nat) (setup : VeIR.Output)
    (blocks : Blocks) (arity : Nat) where
  finish : VeIRCore.Block
  trap : VeIRCore.Block
  one : Ref
  finishAt : blocks["finish"]? = some finish
  finishArgs : finish.args = []
  finishCode : RuntimeFinishCode layout calls cap (VeIR.firstReturnSlot + calls) setup finish arity
  trapAt : blocks["trap"]? = some trap
  trapCode : trap = ⟨"trap", [], #[.store .i64 one (VeIR.ptrRef s!"%slot{VeIR.trapSlot}")], .br ⟨"finish", []⟩⟩
  declared : ConstantsDeclared setup
  oneCached : setup.constants[(64, (1 : UInt64))]? = some one

/-- Discharge the finish and trap code certificates using the actual
    runtime and header executions and the assembler's block mapping. -/
theorem veir_exit_code_of_parts (p : Program) (layout : MemoryLayout) (calls : List Invocation) (cap : Nat)
    (setup body : VeIR.Output) (refs : List Ref) (m : VeIRModule) (blocks : Blocks)
    (runtime : (VeIR.runtime p layout calls cap).run
      {firstLocalSlot := VeIR.firstReturnSlot + calls.length, nextSlot := VeIR.firstReturnSlot + calls.length} = .ok (refs, body))
    (header : (VeIR.header layout body.nextSlot cap (if calls.isEmpty then "finish" else "invoke0")).run
      {body with blocks := #[], localValues := {}} = .ok ((), setup))
    (assembled : VeIR.finishModule setup body refs.length = .ok m)
    (map : buildBlockMap m.blocks = .ok blocks) :
    Nonempty (RuntimeExitCode layout calls.length cap setup blocks refs.length) := by
  let first := VeIR.firstReturnSlot + calls.length
  let initial : VeIR.Output := {firstLocalSlot := first, nextSlot := first}
  obtain ⟨beforeTrap, afterTrap, cut, beforeFinish, afterFinish, prefixExt, trap, cutExt, cutOutput, _,
    begun, built, terminated⟩ := runtimeExitParts p layout calls cap initial body refs runtime
  have trapExt : RuntimeBuilderExtends beforeTrap afterTrap := by
    refine effectApplied trap ?_
    unfold trapEmit
    repeat' builder_step
  have beginExt := effectBegin "finish" [] _ _ _ begun
  have tailExt := effectResultWire layout calls.length cap _ _ _ built
  have termExt := effectTerminate (.ret refs) _ _ _ terminated
  let start := if calls.isEmpty then "finish" else "invoke0"
  have headerExt := veir_header_builder_extends layout body.nextSlot cap start _ _ header
  have assemblyHeader := headerNonempty layout body.nextSlot cap start _ _ header
  have beforeExt := prefixExt.trans (trapExt.trans (cutExt.trans beginExt))
  have fullExt := veir_runtime_builder_extends p layout calls cap initial body refs runtime
  have initialPool : ConstantsDeclared initial := by intro w n r h; simp [initial] at h
  have initialForms : RuntimeConstantForms initial := by intro instr h; simp [initial] at h
  have setupPool : ConstantsDeclared setup := headerExt.declared (fullExt.declared initialPool)
  have setupForms : RuntimeConstantForms setup := headerExt.forms (fullExt.forms initialForms)
  have names : RuntimePoolNames setup := by
    apply veir_runtime_pool_names
    intro name w word h
    obtain ⟨suffix, width, v, same⟩ := setupForms _ h
    exact ⟨suffix, (Instruction.bind.inj same).1⟩
  have safeFirst : beforeFinish.firstLocalSlot = first := beforeExt.firstLocalSlot
  have point := veir_resultWire_point layout calls.length cap beforeFinish afterFinish refs
    (by rw [safeFirst]; exact Nat.le_refl _) built
  have began : beforeFinish.blocks[beforeFinish.point]? = some ⟨"finish", [], #[], none⟩ := by
    cases Except.ok.inj begun
    exact Array.getElem?_push_size
  have emptyCache : beforeFinish.localValues = {} := by cases Except.ok.inj begun; rfl
  obtain ⟨finish, atFinish, finishArgs, code⟩ := veir_finish_code_of_assembly layout calls.length cap setup beforeFinish
    afterFinish body refs m blocks names (beforeExt.declared initialPool) emptyCache assemblyHeader began built point
    (termExt.decls.trans headerExt.decls) terminated assembled map
  have trapReserved : VeIR.trapSlot < beforeTrap.firstLocalSlot := by
    rw [prefixExt.firstLocalSlot]
    have h : VeIR.trapSlot < VeIR.firstReturnSlot := by decide
    change VeIR.trapSlot < first
    dsimp only [first]
    omega
  obtain ⟨one, cached, trapDeclared⟩ := veir_trap_emitted beforeTrap afterTrap trapReserved trap
  have oneAt : setup.constants[(64, (1 : UInt64))]? = some one :=
    headerExt.cache _ _ (termExt.cache _ _ (tailExt.cache _ _ (beginExt.cache _ _ (cutExt.cache _ _ cached))))
  have beginMono := (veir_begin_mono "finish" [] _ _ _ trivial begun).1
  have opened : OpenPoint beforeFinish := ⟨_, began, rfl⟩
  obtain ⟨finishMono, openFinish⟩ := veir_resultWire_mono layout calls.length cap _ _ _ opened built
  have closeMono := (veir_terminate_mono (.ret refs) _ _ _ openFinish terminated).1
  have toBody := cutOutput.trans (beginMono.trans (finishMono.trans closeMono))
  let draft : VeIR.DraftBlock := ⟨"trap", [], #[.store .i64 one (VeIR.ptrRef s!"%slot{VeIR.trapSlot}")],
    some (.br ⟨"finish", []⟩)⟩
  obtain ⟨trapBlock, trapAt, _, _, trapCode⟩ := veir_finish_body_prefix afterTrap setup body m refs.length
    beforeTrap.blocks.size draft blocks assemblyHeader toBody trapDeclared assembled map
  have finishCode : RuntimeFinishCode layout calls.length cap first setup finish refs.length := safeFirst ▸ code
  exact ⟨⟨finish, trapBlock, one, atFinish, finishArgs, finishCode, trapAt, trapCode _ rfl, setupPool, oneAt⟩⟩

/-- No exit code certificate is required from clients of successful `lower`.
    Both proof-ready exit blocks belong to the module's actual block map. -/
theorem veir_lower_exit_code (p : Program) (layout : MemoryLayout) (calls : List Invocation) (cap : Nat)
    (m : VeIRModule) (blocks : Blocks) (lowered : VeIR.lower p layout calls cap = .ok m)
    (map : buildBlockMap m.blocks = .ok blocks) :
    ∃ (setup : VeIR.Output) (slots : Nat),
      VeIR.firstReturnSlot + calls.length ≤ slots ∧ layout.totalSize < 2^63 ∧ cap * 3 < 2^63 ∧
      Nonempty (RuntimeExitCode layout calls.length cap setup blocks m.returnCount) := by
  obtain ⟨refs, body, setup, _, layoutBound, traceBound, _, _, _, _, runtime, header, assembled, arity⟩ :=
    veir_lower_parts p layout calls cap m lowered
  have ext := veir_runtime_builder_extends p layout calls cap _ body refs runtime
  exact ⟨setup, body.nextSlot, ext.nextSlot, layoutBound, by omega,
    arity.symm ▸ veir_exit_code_of_parts p layout calls cap setup body refs m blocks runtime header assembled map⟩

/-- Finish execution directly from the successful lowering. The caller
    supplies the reachable runtime state and its semantic invariants. -/
theorem veir_finish_steps (p : Program) (layout : MemoryLayout) (calls : List Invocation) (cap : Nat)
    (m : VeIRModule) (blocks : Blocks) (lowered : VeIR.lower p layout calls cap = .ok m)
    (map : buildBlockMap m.blocks = .ok blocks) :
    ∃ (setup : VeIR.Output) (slots : Nat) (finish : VeIRCore.Block),
      blocks["finish"]? = some finish ∧
      ∀ (st : VeIRCore.State) (mem : Memory) (returns : Array UInt64) (trace : Array RuntimeEvent) (source : Array MemEvent),
        ConstantsLive setup st → RuntimeFixed setup layout slots (VeIR.firstReturnSlot + calls.length) cap st →
        backingCell st .arena VeIR.trapSlot = some 0 → returns.size = calls.length →
        (∀ i < calls.length, backingCell st .arena (VeIR.firstReturnSlot + i) = returns[i]?) →
        MemoryMatches layout mem st → TraceMatches cap trace st → TraceTags calls trace source →
        ∃ next wire,
          Steps blocks m.returnCount ⟨finish, 0, st⟩ finish.body.size ⟨finish, finish.body.size, next⟩ ∧
          step blocks m.returnCount ⟨finish, finish.body.size, next⟩ = .ok (.done wire) ∧
          WireMatches layout calls cap wire false returns (expectedSnapshot layout mem) source ∧
          decodeWire layout calls cap wire = .ok (false, returns, expectedSnapshot layout mem, source) := by
  obtain ⟨setup, slots, fits, layoutBound, traceBound, ⟨code⟩⟩ := veir_lower_exit_code p layout calls cap m blocks lowered map
  refine ⟨setup, slots, code.finish, code.finishAt, ?_⟩
  intro st mem returns trace source live fixed flag returnSize returnSlots memory recorded tags
  exact veir_finish_steps_of_code layout calls cap slots _ setup blocks code.finish m.returnCount st mem returns trace source
    code.finishCode live fixed (Nat.le_refl _) fits layoutBound traceBound flag returnSize returnSlots memory recorded tags

/-- Trap execution directly from the successful lowering. Writing the trap
    flag and constructing the wire require only the fixed runtime storage. -/
theorem veir_trap_steps (p : Program) (layout : MemoryLayout) (calls : List Invocation) (cap : Nat)
    (m : VeIRModule) (blocks : Blocks) (lowered : VeIR.lower p layout calls cap = .ok m)
    (map : buildBlockMap m.blocks = .ok blocks) :
    ∃ (setup : VeIR.Output) (slots : Nat) (trap finish : VeIRCore.Block),
      blocks["trap"]? = some trap ∧ blocks["finish"]? = some finish ∧
      ∀ (st : VeIRCore.State),
        ConstantsLive setup st → RuntimeFixed setup layout slots (VeIR.firstReturnSlot + calls.length) cap st →
        ∃ next wire,
          Steps blocks m.returnCount ⟨trap, 0, st⟩ (2 + finish.body.size) ⟨finish, finish.body.size, next⟩ ∧
          step blocks m.returnCount ⟨finish, finish.body.size, next⟩ = .ok (.done wire) ∧ wire[0]? = some 1 := by
  obtain ⟨setup, slots, fits, layoutBound, traceBound, ⟨code⟩⟩ := veir_lower_exit_code p layout calls cap m blocks lowered map
  refine ⟨setup, slots, code.trap, code.finish, code.trapAt, code.finishAt, ?_⟩
  intro st live fixed
  rw [code.trapCode]
  exact veir_trap_steps_of_code layout calls.length cap slots _ setup blocks code.finish m.returnCount st code.one
    code.finishCode live fixed code.declared code.oneCached (Nat.le_refl _) fits layoutBound traceBound code.finishAt code.finishArgs

/-- The terminator of the emitted access block depends only on the layout. -/
def accessEntry (layout : MemoryLayout) : VeIRCore.Block :=
  ⟨"access", [VeIR.intRef "%address", VeIR.intRef "%data", VeIR.intRef "%width", VeIR.intRef "%little",
    VeIR.intRef "%op", VeIR.intRef "%resume"], #[], .br ⟨if layout.regions.isEmpty then "trap" else "region0", []⟩⟩

private def accessDraft (layout : MemoryLayout) : VeIR.DraftBlock :=
  let block := accessEntry layout
  ⟨block.label, block.args, block.body, some block.term⟩

def emitRegion (layout : MemoryLayout) (item : MemRegion × Nat) (offset : Nat) :
    VeIR.Emit (ForInStep Nat) := do
  let (region, i) := item
  let next := if i + 1 < layout.regions.length then s!"region{i + 1}" else "trap"
  VeIR.regionDispatch region i offset next
  return .yield (offset + region.size)

private theorem runtime_ok_bind {α β : Type} (a : α) (f : α → Except String β) :
    (Except.ok a >>= f) = f a := rfl

/-- Expose the actual sub-builder runs from memory runtime emission. The
    first block and the dispatch suffix are retained in the same output. -/
private theorem memoryRuntime_parts (layout : MemoryLayout) (cap : Nat) (s t : VeIR.Output)
    (run : (VeIR.memoryRuntime layout cap).run s = .ok ((), t)) :
    t.blocks[s.blocks.size]? = some (accessDraft layout) ∧
    (layout.regions.isEmpty = false → ∃ entryEnd regionEnd loopEnd eventEnd offset,
      (forIn layout.regions.zipIdx 0 (emitRegion layout)).run entryEnd = .ok (offset, regionEnd) ∧
      VeIR.memoryLoop.run regionEnd = .ok ((), loopEnd) ∧
      (VeIR.emitEvent cap).run loopEnd = .ok ((), eventEnd) ∧
      t.blocks = eventEnd.blocks ++ (VeIR.Dispatch.build eventEnd.resumes 0 eventEnd.resumes.size).draftBlocks "dispatch" ∧
      OutputExtends regionEnd t ∧ OutputExtends loopEnd t ∧ OutputExtends eventEnd t ∧
      RuntimeBuilderExtends regionEnd t ∧ RuntimeBuilderExtends loopEnd t ∧ RuntimeBuilderExtends eventEnd t) := by
  let block := accessEntry layout
  let openDraft : VeIR.DraftBlock := ⟨block.label, block.args, block.body, none⟩
  let mid : VeIR.Output := {s with blocks := s.blocks.push openDraft, point := s.blocks.size, localValues := {}}
  have begun : (VeIR.begin "access" [VeIR.intRef "%address", VeIR.intRef "%data", VeIR.intRef "%width",
      VeIR.intRef "%little", VeIR.intRef "%op", VeIR.intRef "%resume"]).run s = .ok ((), mid) := rfl
  have entryOutput : ∀ target : String, (VeIR.branch target).run mid = .ok ((),
      {mid with blocks := mid.blocks.modify mid.point (fun b => {b with term := some (.br ⟨target, []⟩)})}) := fun _ => rfl
  have entryAt (target : String) : (mid.blocks.modify mid.point (fun b => {b with term := some (.br ⟨target, []⟩)}))[s.blocks.size]? =
      some {openDraft with term := some (.br ⟨target, []⟩)} := by
    simp [mid, Array.getElem_modify_self]
  unfold VeIR.memoryRuntime at run
  rw [StateT.run_bind, begun] at run
  simp only [runtime_ok_bind] at run
  by_cases empty : layout.regions.isEmpty = true
  · simp only [empty, ite_true] at run
    rw [entryOutput] at run
    cases Except.ok.inj run
    exact ⟨by simpa only [openDraft, block, accessDraft, accessEntry, empty, ite_true] using entryAt "trap", fun h => by simp [empty] at h⟩
  · simp only [empty, Bool.false_eq_true, ite_false] at run
    rw [StateT.run_bind, entryOutput] at run
    simp only [runtime_ok_bind] at run
    rw [StateT.run_bind] at run
    obtain ⟨⟨offset, regionEnd⟩, regions, rest⟩ := veir_except_bind_ok run
    rw [StateT.run_bind] at rest
    obtain ⟨⟨_, loopEnd⟩, loop, rest⟩ := veir_except_bind_ok rest
    rw [StateT.run_bind] at rest
    obtain ⟨⟨_, eventEnd⟩, event, rest⟩ := veir_except_bind_ok rest
    rw [StateT.run_bind, StateT.run_get] at rest
    let tree := VeIR.Dispatch.build eventEnd.resumes 0 eventEnd.resumes.size
    have ranDispatch : (VeIR.emitDispatch "dispatch" tree).run eventEnd = .ok ((), t) := rest
    have output := (veir_emitDispatch_mono "dispatch" tree _ _ _ trivial ranDispatch).1
    have loopOut := (veir_memoryLoop_mono _ _ _ trivial loop).1
    have eventOut := (veir_emitEvent_mono cap _ _ _ trivial event).1
    have loopPool := effectApplied loop effectByteLoop
    have eventPool := effectApplied event (effectEvent cap)
    have dispatchPool := effectApplied ranDispatch (effectDispatch "dispatch" tree)
    have dispatchBlocks : t.blocks = eventEnd.blocks ++ tree.draftBlocks "dispatch" := by cases Except.ok.inj ranDispatch; rfl
    let closed := mid.blocks.modify mid.point (fun b => {b with term := some (.br ⟨"region0", []⟩)})
    let entryEnd : VeIR.Output := {mid with blocks := closed}
    have zipped : (forIn layout.regions.zipIdx 0 (emitRegion layout)).run entryEnd = .ok (offset, regionEnd) := regions
    have regionOut := (EmitMono.forIn layout.regions.zipIdx 0 (fun _ _ => True) (emitRegion layout)
      (by intro pair _ n; rcases pair with ⟨r,i⟩; exact EmitMono.bind (veir_regionDispatch_mono _ _ _ _) fun _ =>
        (pureMono _ _).weaken (fun _ h => h) (fun step _ _ => by cases step <;> trivial)))
      entryEnd offset regionEnd trivial zipped |>.1
    have existing : entryEnd.blocks[s.blocks.size]? = some (accessDraft layout) := by
      simpa only [entryEnd, closed, openDraft, block, accessDraft, accessEntry, empty, Bool.false_eq_true, ite_false] using entryAt "region0"
    have toFinal := regionOut.trans (loopOut.trans (eventOut.trans output))
    exact ⟨toFinal.keepsClosed _ _ existing rfl,
      fun _ => ⟨entryEnd, regionEnd, loopEnd, eventEnd, offset, zipped, loop, event, dispatchBlocks,
        loopOut.trans (eventOut.trans output), eventOut.trans output, output,
        loopPool.trans (eventPool.trans dispatchPool), eventPool.trans dispatchPool, dispatchPool⟩⟩

/-- The successful-lowering witnesses common to the access, finish and trap
    proofs. The memory phase exists whenever the body before it has a resume. -/
theorem veir_lower_memory_parts (p : Program) (layout : MemoryLayout) (calls : List Invocation) (cap : Nat)
    (m : VeIRModule) (blocks : Blocks) (lowered : VeIR.lower p layout calls cap = .ok m)
    (map : buildBlockMap m.blocks = .ok blocks) :
    ∃ setup body beforeMemory afterMemory,
      Nonempty (RuntimeExitCode layout calls.length cap setup blocks m.returnCount) ∧
      RuntimeConstantForms setup ∧
      VeIR.firstReturnSlot + calls.length ≤ body.nextSlot ∧ layout.totalSize < 2^63 ∧ cap * 3 < 2^60 ∧
      (∀ (phase : VeIR.Output) (b : VeIRCore.Block), OutputExtends phase body →
        (⟨b.label, b.args, b.body, some b.term⟩ : VeIR.DraftBlock) ∈ phase.blocks → blocks[b.label]? = some b) ∧
      (beforeMemory.resumes.isEmpty = false →
        (VeIR.memoryRuntime layout cap).run beforeMemory = .ok ((), afterMemory) ∧
        blocks["access"]? = some (accessEntry layout) ∧
        (layout.regions.isEmpty = false → ∃ entryEnd regionEnd loopEnd eventEnd offset,
          (forIn layout.regions.zipIdx 0 (emitRegion layout)).run entryEnd = .ok (offset, regionEnd) ∧
          VeIR.memoryLoop.run regionEnd = .ok ((), loopEnd) ∧
          (VeIR.emitEvent cap).run loopEnd = .ok ((), eventEnd) ∧
          OutputExtends regionEnd body ∧ OutputExtends loopEnd body ∧ OutputExtends eventEnd body ∧
          (∀ (key : Nat × UInt64) (ref : Ref), regionEnd.constants[key]? = some ref → setup.constants[key]? = some ref) ∧
          (∀ (key : Nat × UInt64) (ref : Ref), loopEnd.constants[key]? = some ref → setup.constants[key]? = some ref) ∧
          (∀ (key : Nat × UInt64) (ref : Ref), eventEnd.constants[key]? = some ref → setup.constants[key]? = some ref) ∧
          (∀ b ∈ (VeIR.Dispatch.build eventEnd.resumes 0 eventEnd.resumes.size).blocks "dispatch", blocks[b.label]? = some b))) := by
  obtain ⟨refs, body, setup, _, layoutBound, traceBound, _, _, _, _, runtime, header, assembled, arity⟩ :=
    veir_lower_parts p layout calls cap m lowered
  have slots := (veir_runtime_builder_extends p layout calls cap _ body refs runtime).nextSlot
  let first := VeIR.firstReturnSlot + calls.length
  let initial : VeIR.Output := {firstLocalSlot := first, nextSlot := first}
  obtain ⟨_, beforeMemory, afterMemory, beforeFinish, afterFinish, _, _, _, _, memoryCase, begun, built, terminated⟩ :=
    runtimeExitParts p layout calls cap initial body refs runtime
  have opened : OpenPoint beforeFinish := by
    cases Except.ok.inj begun
    exact ⟨_, Array.getElem?_push_size, rfl⟩
  have beginOut := (veir_begin_mono "finish" [] _ _ _ trivial begun).1
  obtain ⟨finishOut, openFinish⟩ := veir_resultWire_mono layout calls.length cap _ _ _ opened built
  have closeOut := (veir_terminate_mono (.ret refs) _ _ _ openFinish terminated).1
  have tailOut := beginOut.trans (finishOut.trans closeOut)
  have headerBuilt := headerNonempty layout body.nextSlot cap _ _ _ header
  have headerPool := veir_header_builder_extends layout body.nextSlot cap _ _ _ header
  have tailPool := (effectBegin "finish" [] _ _ _ begun).trans
    ((effectResultWire layout calls.length cap _ _ _ built).trans (effectApplied terminated (effectTerminate _)))
  have retains (phase : VeIR.Output) (b : VeIRCore.Block) (ext : OutputExtends phase body)
      (inPhase : (⟨b.label, b.args, b.body, some b.term⟩ : VeIR.DraftBlock) ∈ phase.blocks) :
      blocks[b.label]? = some b := by
    obtain ⟨i, hi, atIndex⟩ := Array.mem_iff_getElem.mp inPhase
    have atDraft := (Array.getElem?_eq_getElem hi).trans (congrArg some atIndex)
    obtain ⟨_, found, _, _, exactCode⟩ := veir_finish_body_prefix phase setup body m refs.length i _ blocks
      headerBuilt ext atDraft assembled map
    rw [exactCode _ rfl] at found
    exact found
  have initForms : RuntimeConstantForms initial := by intro instr h; simp [initial] at h
  have forms := headerPool.forms ((veir_runtime_builder_extends p layout calls cap _ _ _ runtime).forms initForms)
  refine ⟨setup, body, beforeMemory, afterMemory,
    arity.symm ▸ veir_exit_code_of_parts p layout calls cap setup body refs m blocks runtime header assembled map,
    forms, slots, layoutBound, traceBound, retains, ?_⟩
  intro hasMemory
  have memory : (VeIR.memoryRuntime layout cap).run beforeMemory = .ok ((), afterMemory) := by
    simpa only [hasMemory, Bool.false_eq_true, ite_false] using memoryCase
  obtain ⟨entryAt, parts⟩ := memoryRuntime_parts layout cap beforeMemory afterMemory memory
  obtain ⟨entry, atEntry, _, _, entryCode⟩ := veir_finish_body_prefix afterMemory setup body m refs.length _
    (accessDraft layout) blocks headerBuilt tailOut entryAt assembled map
  refine ⟨memory, ?_, ?_⟩
  · rw [entryCode _ rfl] at atEntry
    exact atEntry
  · intro nonempty
    obtain ⟨entryEnd, regionEnd, loopEnd, eventEnd, offset, regions, loop, event, dispatch, regionOut, loopOut, eventOut, regionPool, loopPool, eventPool⟩ := parts nonempty
    refine ⟨entryEnd, regionEnd, loopEnd, eventEnd, offset, regions, loop, event, regionOut.trans tailOut,
      loopOut.trans tailOut, eventOut.trans tailOut,
      (fun key ref h => headerPool.cache key ref (tailPool.cache key ref (regionPool.cache key ref h))),
      (fun key ref h => headerPool.cache key ref (tailPool.cache key ref (loopPool.cache key ref h))),
      (fun key ref h => headerPool.cache key ref (tailPool.cache key ref (eventPool.cache key ref h))), ?_⟩
    intro b member
    obtain ⟨i, inside, atBlock⟩ := List.mem_iff_getElem.mp member
    let draft : VeIR.DraftBlock := ⟨b.label, b.args, b.body, some b.term⟩
    have atDraft : afterMemory.blocks[eventEnd.blocks.size + i]? = some draft := by
      rw [dispatch, Array.getElem?_append_right (by omega), Nat.add_sub_cancel_left, VeIR.Dispatch.draftBlocks,
        Array.getElem?_map, List.getElem?_toArray, List.getElem?_eq_getElem inside, atBlock]
      rfl
    obtain ⟨kept, found, _, _, code⟩ := veir_finish_body_prefix afterMemory setup body m refs.length _ draft
      blocks headerBuilt tailOut atDraft assembled map
    rw [code _ rfl] at found
    exact found

private theorem constant_cached_of_run (s t : VeIR.Output) (w : Width) (n : UInt64) (r : Ref)
    (run : (VeIR.constant n w.bits).run s = .ok (r, t)) : t.constants[(w.bits, n)]? = some r := by
  have checked : Width.checked w.bits = .ok w := by
    cases w with
    | mk bits pos le => simp [Width.checked, pos, le]
  unfold VeIR.constant at run
  rw [StateT.run_bind, StateT.run_get] at run
  simp only [pure_bind] at run
  split at run
  · rename_i found
    cases Except.ok.inj run
    exact found
  · rw [checked] at run
    cases Except.ok.inj run
    simp

private def clearTail (entryZero traceSize : Ref) (start : String) : VeIR.Emit Unit := do
  VeIR.begin "clear" [VeIR.intRef "%clearIndex"]
  VeIR.condBranch (← VeIR.cmp .ult (VeIR.intRef "%clearIndex") traceSize) "clearStep" start
  VeIR.begin "clearStep"
  VeIR.store entryZero (← VeIR.gepDyn (VeIR.ptrRef "%trace") .i64 (VeIR.intRef "%clearIndex"))
  let index ← VeIR.bin .add (VeIR.intRef "%clearIndex") (← VeIR.lit 1)
  VeIR.branch "clear" [index]

private theorem cursorAdd {first : Nat} (instruction : Instruction) : CursorEffect first (VeIR.addInstruction instruction) := by
  refine ⟨effectAdd instruction, ?_⟩
  intro _ _ _ _ run
  cases Except.ok.inj run
  rfl

private theorem cursorGet {first : Nat} : CursorEffect first (get : VeIR.Emit VeIR.Output) := by
  refine ⟨effectGet, ?_⟩
  intro _ _ _ _ run
  cases Except.ok.inj run
  rfl

private theorem cursorGepOp {first : Nat} (base : Ref) (elem : Element) (i : Nat) : CursorEffect first (VeIR.gepOp base elem i) := by
  unfold VeIR.gepOp
  split
  · exact cursorPure _ _
  · exact cursorBind (cursorConst _ _ _) fun _ => cursorPure _ _

local macro "header_cursor" : tactic => `(tactic|
  repeat' first
    | with_reducible
      first
      | apply cursorRange | apply cursorFor | apply cursorGepOp | apply cursorGep
      | apply cursorGet | apply cursorAdd | apply cursorConst | apply cursorPure | apply cursorBind | intro _
    | unfold VeIR.bindNamed
    | unfold VeIR.store
    | unfold VeIR.lit)

local macro "header_open" : tactic => `(tactic|
  repeat' first
    | with_reducible
      first
      | apply openRangeLoop | apply openListLoop | apply openGepOp | apply openGep
      | apply openGet | apply veir_append_mono | apply veir_constant_mono | apply openPure | apply openThen | intro _
    | unfold VeIR.bindNamed
    | unfold VeIR.store
    | unfold VeIR.lit)

private theorem keepOpenAt {α : Type} {s t : VeIR.Output} {action : VeIR.Emit α} {r : α}
    (run : action.run s = .ok (r, t)) (openEmit : OpenEmit action) (cursor : CursorEffect s.firstLocalSlot action)
    (current : OpenPoint s) :
    OutputExtends s t ∧ OpenPoint t ∧ t.point = s.point := by
  obtain ⟨extended, openNext⟩ := openEmit _ _ _ current run
  exact ⟨extended, openNext, cursor.point _ _ _ rfl run⟩

private theorem header_tail_run (layout : MemoryLayout) (slots cap : Nat) (start : String) (s out : VeIR.Output)
    (run : (VeIR.header layout slots cap start).run s = .ok ((), out)) :
    ∃ cut size zero, 0 < cut.blocks.size ∧
      (clearTail zero size start).run cut = .ok ((), out) ∧
      cut.constants[(64, (cap*3).toUInt64)]? = some size ∧ cut.constants[(64, (0 : UInt64))]? = some zero ∧
      ∃ (draft : VeIR.DraftBlock), cut.blocks[s.blocks.size]? = some draft ∧
        draft.label = "entry" ∧ draft.args = [] ∧ draft.term = some (.br ⟨"clear", [zero]⟩) ∧
        ∃ arenaSize : Ref, cut.constants[(64, slots.toUInt64)]? = some arenaSize ∧
          draft.body[0]? = some (.bind "%arena" (.alloca .arena .i64 arenaSize)) := by
  unfold VeIR.header at run
  rw [StateT.run_bind] at run
  obtain ⟨⟨_, entry⟩, began, run⟩ := veir_except_bind_ok run
  have op := (veir_begin_mono "entry" [] _ _ _ trivial began).2
  have position : entry.point = s.blocks.size := by cases Except.ok.inj began; rfl
  have entryDraft : entry.blocks[s.blocks.size]? = some ⟨"entry", [], #[], none⟩ := by
    cases Except.ok.inj began
    exact Array.getElem?_push_size
  rw [StateT.run_bind] at run
  obtain ⟨⟨arenaSize, sized⟩, litRun, run⟩ := veir_except_bind_ok run
  have constAt := constant_cached_of_run entry sized w64 slots.toUInt64 arenaSize litRun
  have ⟨sameBlocks, samePoint⟩ := veir_constant_blocks _ _ _ _ _ litRun
  rw [StateT.run_bind] at run
  obtain ⟨⟨_, arena⟩, allocateRun, run⟩ := veir_except_bind_ok run
  let instr := Instruction.bind "%arena" (.alloca .arena .i64 arenaSize)
  let first : VeIR.DraftBlock := ⟨"entry", [], #[instr], none⟩
  have allocatedAt : arena.blocks[s.blocks.size]? = some first := by
    cases Except.ok.inj allocateRun
    simp [first, instr, Array.getElem?_modify, sameBlocks, samePoint, position, entryDraft]
  have position : arena.point = s.blocks.size := by
    cases Except.ok.inj allocateRun
    exact samePoint.trans position
  have op : OpenPoint arena := ⟨first, by simpa only [position] using allocatedAt, rfl⟩
  have arenaCached := (effectApplied allocateRun (effectAdd instr)).cache _ _ constAt
  have all := OutputExtends.refl arena
  iterate 4
    rw [StateT.run_bind] at run
    obtain ⟨⟨_, _⟩, ran, run⟩ := veir_except_bind_ok run
    obtain ⟨x, op, point⟩ := keepOpenAt ran (by header_open) (by header_cursor) op
    have all := all.trans x
    have position := point.trans position
    have arenaCached := (effectApplied ran (by
      try unfold VeIR.bindNamed
      repeat' builder_step)).cache _ _ arenaCached
  rw [StateT.run_bind] at run
  obtain ⟨⟨size, sizeOut⟩, sizeRun, run⟩ := veir_except_bind_ok run
  obtain ⟨x, op, point⟩ := keepOpenAt sizeRun (veir_constant_mono _ _) (cursorConst _ _ _) op
  have all := all.trans x
  have position := point.trans position
  have arenaCached := (effectApplied sizeRun (effectLit _)).cache _ _ arenaCached
  have sizeCached := constant_cached_of_run _ sizeOut w64 (cap*3).toUInt64 size sizeRun
  iterate 2
    rw [StateT.run_bind] at run
    obtain ⟨⟨_, _⟩, ran, run⟩ := veir_except_bind_ok run
    have step := effectApplied ran (by
      try unfold VeIR.bindNamed
      repeat' builder_step)
    obtain ⟨x, op, point⟩ := keepOpenAt ran (by header_open) (by header_cursor) op
    have all := all.trans x
    have position := point.trans position
    have arenaCached := step.cache _ _ arenaCached
    have sizeCached := step.cache _ _ sizeCached
  rw [StateT.run_bind] at run
  obtain ⟨⟨zero, zeroOut⟩, zeroRun, run⟩ := veir_except_bind_ok run
  have step := effectApplied zeroRun (effectLit _)
  obtain ⟨x, op, point⟩ := keepOpenAt zeroRun (veir_constant_mono _ _) (cursorConst _ _ _) op
  have all := all.trans x
  have position := point.trans position
  have arenaCached := step.cache _ _ arenaCached
  have sizeCached := step.cache _ _ sizeCached
  have zeroCached := constant_cached_of_run _ zeroOut w64 0 zero zeroRun
  iterate 5
    rw [StateT.run_bind] at run
    obtain ⟨⟨_, _⟩, ran, run⟩ := veir_except_bind_ok run
    have step := effectApplied ran (by
      try unfold VeIR.bindNamed
      try unfold VeIR.gep
      repeat' builder_step)
    obtain ⟨x, op, point⟩ := keepOpenAt ran (by header_open) (by header_cursor) op
    have all := all.trans x
    have position := point.trans position
    have arenaCached := step.cache _ _ arenaCached
    have sizeCached := step.cache _ _ sizeCached
    have zeroCached := step.cache _ _ zeroCached
  rw [StateT.run_bind] at run
  obtain ⟨⟨_, cut⟩, branched, ran⟩ := veir_except_bind_ok run
  have step := effectApplied branched (effectBranch _ _)
  obtain ⟨enter, enterAt, extendsEntry⟩ := all.blocks _ _ allocatedAt
  have valid : 0 < cut.blocks.size := by
    have atCut := (veir_terminate_mono _ _ _ _ op branched).1
    obtain ⟨_, found, _⟩ := atCut.blocks _ _ enterAt
    exact Nat.zero_lt_of_lt (Array.getElem?_eq_some_iff.mp found).1
  refine ⟨cut, size, zero, valid, ran, step.cache _ _ sizeCached, step.cache _ _ zeroCached, ?_⟩
  have arenaFirst : enter.body[0]? = some instr := by
    obtain ⟨rest, prefixBody⟩ := extendsEntry.body
    rw [← Array.getElem?_toList, ← prefixBody]
    rfl
  cases Except.ok.inj branched
  exact ⟨{enter with term := some (.br ⟨"clear", [zero]⟩)},
    by simp [Array.getElem?_modify, position, enterAt], extendsEntry.label, extendsEntry.args, rfl, arenaSize, step.cache _ _ arenaCached, arenaFirst⟩

private theorem modify_pushed {α : Type} (a : Array α) (x : α) (f : α → α) :
    (a.push x).modify a.size f = a.push (f x) := by
  apply Array.ext
  · simp
  · intro i h₁ h₂
    by_cases hi : i = a.size
    · subst i
      simp [Array.getElem_modify_self]
    · have lt : i < a.size := by simp at h₂; omega
      simp [Array.getElem_modify, Ne.symm hi, Array.getElem_push_lt lt]

private def draftOf (block : VeIRCore.Block) : VeIR.DraftBlock :=
  ⟨block.label, block.args, block.body, some block.term⟩

private theorem clearTail_blocks (entryZero traceSize : Ref) (start : String) (s out : VeIR.Output)
    (run : (clearTail entryZero traceSize start).run s = .ok ((), out)) :
    ∃ c : ClearCode, c.start = start ∧ c.zero = entryZero ∧ c.size = traceSize ∧
      out.blocks[s.blocks.size]? = some (draftOf c.guard) ∧
      out.blocks[s.blocks.size + 1]? = some (draftOf c.body) ∧
      out.constants[(64, (1 : UInt64))]? = some c.one ∧
      (∀ (key : Nat × UInt64) (ref : Ref), s.constants[key]? = some ref → out.constants[key]? = some ref) ∧
      (∀ i < s.blocks.size, out.blocks[i]? = s.blocks[i]?) := by
  let idx := VeIR.intRef "%clearIndex"
  let test := s!"%v{s.nextName}"
  let ptr := s!"%v{s.nextName + 1}"
  let guard : VeIRCore.Block := ⟨"clear", [idx], #[.bind test (.icmp .ult w64 idx traceSize)],
    .condBr (VeIR.intRef test w1) ⟨"clearStep", []⟩ ⟨start, []⟩⟩
  let skeleton : VeIR.DraftBlock := ⟨"clearStep", [], #[.bind ptr (.gepDyn .i64 (VeIR.ptrRef "%trace") idx),
    .store .i64 entryZero (VeIR.ptrRef ptr)], none⟩
  let mid : VeIR.Output := {s with
    nextName := s.nextName + 2, point := s.blocks.size + 1
    blocks := (s.blocks.push (draftOf guard)).push skeleton, localValues := {}}
  let preamble : VeIR.Emit Unit := do
    VeIR.begin "clear" [VeIR.intRef "%clearIndex"]
    VeIR.condBranch (← VeIR.cmp .ult (VeIR.intRef "%clearIndex") traceSize) "clearStep" start
    VeIR.begin "clearStep"
    VeIR.store entryZero (← VeIR.gepDyn (VeIR.ptrRef "%trace") .i64 (VeIR.intRef "%clearIndex"))
  have setup : preamble.run s = .ok ((), mid) := by
    -- The two fresh bindings and the named blocks are computed directly.
    simp [preamble, VeIR.cmp, VeIR.gepDyn, VeIR.condBranch, VeIR.terminate, VeIR.begin, VeIR.store,
      VeIR.addInstruction, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_modify, runtime_ok_bind,
      veir_inst, mid, guard, draftOf, skeleton, idx, test, ptr, show Width.checked 64 = .ok w64 by rfl,
      pure, Except.pure, liftM, monadLift, MonadLift.monadLift, modify_pushed, Op.resultType, VeIR.intRef, VeIR.ptrRef]
  have chained : (preamble >>= fun _ => do
      let index ← VeIR.bin .add idx (← VeIR.lit 1)
      VeIR.branch "clear" [index]).run s = .ok ((), out) := by
    simpa only [preamble, clearTail, bind_assoc] using run
  rw [StateT.run_bind, setup] at chained
  simp only [runtime_ok_bind] at chained
  -- Split the hoisted `1` from the arithmetic so the proof works on cache
  -- hits as well as misses.
  have rest : (VeIR.lit 1 >>= fun one => do
      let index ← VeIR.bin .add idx one
      VeIR.branch "clear" [index]).run mid = .ok ((), out) := by
    exact chained
  rw [StateT.run_bind] at rest
  obtain ⟨⟨one, withOne⟩, literal, rest⟩ := veir_except_bind_ok rest
  have cachedOne := constant_cached_of_run mid withOne w64 1 one literal
  have extendsPool := (effectApplied literal (effectLit _)).cache
  have shape := veir_constant_blocks _ _ _ _ _ literal
  let nextName := s!"%v{withOne.nextName}"
  let nextRef := VeIR.intRef nextName
  let c : ClearCode := ⟨traceSize, entryZero, one, test, ptr, nextName, start⟩
  let after : VeIR.Output := {withOne with
    nextName := withOne.nextName + 1
    blocks := withOne.blocks.modify withOne.point fun b => {b with body := b.body.push (.bind nextName (.binop .add w64 idx one))}}
  have emitted : (VeIR.bin .add idx one).run withOne = .ok (nextRef, after) := rfl
  rw [StateT.run_bind, emitted] at rest
  simp only [runtime_ok_bind] at rest
  have terminated : (VeIR.branch "clear" [nextRef]).run after = .ok ((),
      {after with blocks := after.blocks.modify after.point fun b => {b with term := some (.br ⟨"clear", [nextRef]⟩)}}) := rfl
  rw [terminated] at rest
  cases Except.ok.inj rest
  refine ⟨c, rfl, rfl, rfl, ?_, ?_, cachedOne, (fun key ref h => extendsPool key ref h), ?_⟩
  · simp [after, shape.1, shape.2, mid, guard, c, ClearCode.guard, Array.getElem?_modify, Array.getElem?_push, idx]
  · simp only [after, shape.1, shape.2, mid]
    rw [← Array.size_push (xs := s.blocks) (v := draftOf guard), modify_pushed, modify_pushed, Array.getElem?_push_size]
    rfl
  · intro i hi
    have ne : s.blocks.size + 1 ≠ i := by omega
    simp only [after, shape.1, shape.2, mid, Array.getElem?_modify, ne, ite_false]
    have bound : i < (s.blocks.push (draftOf guard)).size := by simp; omega
    rw [Array.getElem?_push_lt bound, Array.getElem_push_lt hi, ← Array.getElem?_eq_getElem hi]

/-- Both blocks of the trace clearing loop come from the actual header run
    and appear in the assembled map after the hoisted entry declarations. -/
theorem veir_lower_clear_code (p : Program) (layout : MemoryLayout) (calls : List Invocation) (cap : Nat)
    (m : VeIRModule) (blocks : Blocks) (lowered : VeIR.lower p layout calls cap = .ok m)
    (mapped : buildBlockMap m.blocks = .ok blocks) :
    ∃ (setup : VeIR.Output) (bodySlots : Nat) (entry : VeIRCore.Block) (c : ClearCode), c.start = (if calls.isEmpty then "finish" else "invoke0") ∧
      m.blocks[0]? = some entry ∧ blocks["entry"]? = some entry ∧ entry.args = [] ∧
      entry.term = .br ⟨"clear", [c.zero]⟩ ∧
      blocks["clear"]? = some c.guard ∧ blocks["clearStep"]? = some c.body ∧
      ConstantsDeclared setup ∧ setup.constants[(64, (cap*3).toUInt64)]? = some c.size ∧
      setup.constants[(64, (0 : UInt64))]? = some c.zero ∧ setup.constants[(64, (1 : UInt64))]? = some c.one ∧
      ∃ arenaSize : Ref, setup.constants[(64, bodySlots.toUInt64)]? = some arenaSize ∧
        entry.body[setup.constantDecls.size]? = some (.bind "%arena" (.alloca .arena .i64 arenaSize)) := by
  obtain ⟨refs, body, setup, _, _, _, _, _, _, _, runtime, header, assembled, _⟩ :=
    veir_lower_parts p layout calls cap m lowered
  obtain ⟨cut, size, zero, nonzero, tail, sizeCached, zeroCached, draft, atCut, label, args, edge, arenaSize, arenaCached, arenaFirst⟩ := header_tail_run layout body.nextSlot cap _ _ _ header
  obtain ⟨c, start, zeroEq, sizeEq, guard, loop, one, cache, keeps⟩ := clearTail_blocks zero size _ _ _ tail
  have kept (i : Nat) (b : VeIRCore.Block) (pos : 0 < i) (h : setup.blocks[i]? = some (draftOf b)) :
      blocks[b.label]? = some b := by
    have inside := Array.getElem?_eq_some_iff.mp h |>.1
    have located : (setup.blocks ++ body.blocks)[i]? = some (draftOf b) := by
      rwa [Array.getElem?_append_left inside]
    have compiled := veir_finishModule_block setup body m refs.length i (draftOf b) b.term assembled located rfl
    have atIndex : m.blocks[i]? = some b := by
      cases b
      simpa only [draftOf, beq_iff_eq, Nat.ne_of_gt pos, ite_false] using compiled
    exact (veir_buildBlockMap_sound _ _ mapped).2.1 b
      (List.mem_of_getElem? (Array.getElem?_toList.trans atIndex))
  have bodyDecl := (veir_runtime_builder_extends p layout calls cap _ _ _ runtime).declared
    veir_empty_constants_declared
  have setupDecl := (veir_header_builder_extends layout body.nextSlot cap _ _ _ header).declared bodyDecl
  let entry : VeIRCore.Block := ⟨"entry", [], setup.constantDecls ++ draft.body, .br ⟨"clear", [c.zero]⟩⟩
  have atSetup : setup.blocks[0]? = some draft := by
    rw [keeps _ nonzero]
    exact atCut
  have inAssembler : (setup.blocks ++ body.blocks)[0]? = some draft :=
    (Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp atSetup).1).trans atSetup
  have inModule : m.blocks[0]? = some entry := by
    have compiled := veir_finishModule_block setup body m refs.length 0 draft _ assembled inAssembler edge
    simpa only [entry, label, args, zeroEq, beq_self_eq_true, ite_true] using compiled
  have inMap : blocks["entry"]? = some entry := (veir_buildBlockMap_sound _ _ mapped).2.1 entry
    (List.mem_of_getElem? (Array.getElem?_toList.trans inModule))
  refine ⟨setup, body.nextSlot, entry, c, start, inModule, inMap, rfl, rfl, kept _ _ nonzero guard, kept _ _ (by omega) loop, setupDecl,
    sizeEq.symm ▸ cache _ _ sizeCached, zeroEq.symm ▸ cache _ _ zeroCached, one,
    arenaSize, cache _ _ arenaCached, ?_⟩
  change (setup.constantDecls ++ draft.body)[setup.constantDecls.size]? = _
  rw [Array.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  exact arenaFirst

/-- When lowering emits a memory runtime for an empty layout, its real access
    block transfers directly to the real trap block. The condition on resumes
    accounts for the builder omitting the entire memory runtime when unused. -/
theorem veir_empty_access_steps (p : Program) (calls : List Invocation) (cap : Nat)
    (m : VeIRModule) (blocks : Blocks) (lowered : VeIR.lower p ⟨[]⟩ calls cap = .ok m)
    (map : buildBlockMap m.blocks = .ok blocks) :
    ∃ (beforeMemory setup body : VeIR.Output),
      beforeMemory.resumes.isEmpty = false →
        ∃ trap, blocks["access"]? = some (accessEntry ⟨[]⟩) ∧ blocks["trap"]? = some trap ∧
          ∀ st : VeIRCore.State,
            ConstantsLive setup st → RuntimeFixed setup ⟨[]⟩ body.nextSlot (VeIR.firstReturnSlot + calls.length) cap st →
            Steps blocks m.returnCount ⟨accessEntry ⟨[]⟩, 0, st⟩ 1 ⟨trap, 0, st⟩ ∧
            ConstantsLive setup st ∧ RuntimeFixed setup ⟨[]⟩ body.nextSlot (VeIR.firstReturnSlot + calls.length) cap st := by
  obtain ⟨setup, body, before, _, ⟨exits⟩, _, _, _, _, _, memory⟩ :=
    veir_lower_memory_parts p ⟨[]⟩ calls cap m blocks lowered map
  refine ⟨before, setup, body, fun used => ⟨exits.trap, (memory used).2.1, exits.trapAt, ?_⟩⟩
  intro st live fixed
  have noArgs : exits.trap.args = [] := by rw [exits.trapCode]
  exact ⟨veir_access_empty_steps blocks m.returnCount st exits.trap exits.trapAt noArgs, live, fixed⟩

end Silmaril.Proofs.Machine.BNIL.VeIRSound
