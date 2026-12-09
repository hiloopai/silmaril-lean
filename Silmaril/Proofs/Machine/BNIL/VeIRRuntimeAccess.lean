module

public import Silmaril.Proofs.Machine.BNIL.VeIRRuntimeBase
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeBase
import all Silmaril.Proofs.Machine.BNIL.VeIRCFG
import all Silmaril.Proofs.Machine.BNIL.VeIRSimulation
import all Silmaril.Proofs.Machine.BNIL.VeIRMemory

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

/-- Names outside the definitions of the emitted dispatch subtree cannot be
    modified on any of its paths. The selected target takes no arguments. -/
def DispatchPreserved (tree : VeIR.Dispatch) (label : String) (name : String) : Prop :=
  ∀ b ∈ tree.blocks label, name ∉ b.definitions

/-- Execution of the emitted continuation tree, recording its SSA frame
    property as well as memory preservation. -/
theorem veir_dispatch_steps_frame (blocks : Blocks) (returns : Nat) (tree : VeIR.Dispatch)
    (label : String) (st : VeIRCore.State) (key : UInt64) (destination : VeIRCore.Block)
    (present : ∀ b ∈ tree.blocks label, blocks[b.label]? = some b)
    (read : st.integer w64 (VeIR.intRef "%resume") = .ok key)
    (found : blocks[tree.route key]? = some destination) (args : destination.args = []) :
    ∃ fuel next, Steps blocks returns ⟨tree.entryBlock label, 0, st⟩ fuel ⟨destination, 0, next⟩ ∧
      next.memory = st.memory ∧ ∀ name, DispatchPreserved tree label name → next.values[name]? = st.values[name]? := by
  induction tree generalizing label st with
  | leaf target =>
    exact ⟨1, st, .next (step_empty_branch rfl rfl found args) (.refl _), rfl, fun _ _ => rfl⟩
  | split pivot left right ihLeft ihRight =>
    let tree := VeIR.Dispatch.split pivot left right
    let root := tree.entryBlock label
    let bound := VeIR.Dispatch.pivotRef label
    let test := VeIR.Dispatch.testRef label
    let withBound := {st with values := st.values.insert bound.name (.int w64 pivot.toUInt64)}
    let withTest := {withBound with values := withBound.values.insert test.name (.int w1 (truth (key < pivot.toUInt64)))}
    have setBound : execInstruction st (.bind bound.name (.const w64 pivot.toUInt64)) = .ok withBound := by
      simp only [execInstruction, evalOp, bind, Except.bind, pure, Except.pure,
        show w64.bits = 64 by rfl, runtime_mask64]
      rfl
    have stillRead : withBound.integer w64 (VeIR.intRef "%resume") = .ok key :=
      (integer_insert_other st _ _ _ _ (dispatch_pivot_not_resume label)).trans read
    have boundRead : withBound.integer w64 bound = .ok pivot.toUInt64 := integer_insert st w64 bound _ rfl
    have testRead : withTest.integer w64 (VeIR.intRef "%resume") = .ok key :=
      (integer_insert_other withBound _ _ _ _ (dispatch_test_not_resume label)).trans stillRead
    have select (child : VeIRCore.Block)
        (target : blocks[if key < pivot.toUInt64 then VeIR.Dispatch.leftLabel label else
          VeIR.Dispatch.rightLabel label]? = some child) (childArgs : child.args = []) :
        Steps blocks returns ⟨root, 0, st⟩ 3 ⟨child, 0, withTest⟩ :=
      .next (step_instruction rfl setBound)
        (veir_runtime_ult_steps blocks returns root child withBound 1 (VeIR.intRef "%resume") bound
          key pivot.toUInt64 test.name _ _ stillRead boundRead rfl rfl rfl target childArgs)
    have keep (name : String) (h : DispatchPreserved tree label name) : withTest.values[name]? = st.values[name]? := by
      have member : root ∈ tree.blocks label := by rw [VeIR.Dispatch.blocks.eq_def]; exact List.mem_cons_self
      have fresh := h root member
      have rejects : name ≠ bound.name ∧ name ≠ test.name := by
        change name ∉ [bound.name, test.name] at fresh
        simpa using fresh
      simp [withTest, withBound, Std.HashMap.getElem?_insert, Ne.symm rejects.1, Ne.symm rejects.2]
    by_cases low : key < pivot.toUInt64
    · let l := VeIR.Dispatch.leftLabel label
      have haveLeft : ∀ b ∈ left.blocks l, blocks[b.label]? = some b := by
        intro b mem
        apply present b
        simp [VeIR.Dispatch.blocks, l, mem]
      have selected : blocks[l]? = some (left.entryBlock l) := by
        have member : left.entryBlock l ∈ left.blocks l := by rw [VeIR.Dispatch.blocks.eq_def]; exact List.mem_cons_self
        have labelEq : (left.entryBlock l).label = l := by cases left <;> rfl
        simpa only [labelEq] using haveLeft _ member
      have childArgs : (left.entryBlock l).args = [] := by cases left <;> rfl
      have childDest : blocks[left.route key]? = some destination := by
        simpa [VeIR.Dispatch.route, evalPred, low] using found
      obtain ⟨fuel, next, steps, mem, frame⟩ := ihLeft l withTest haveLeft testRead childDest
      have enter := select _ (by simpa only [low, ite_true] using selected) childArgs
      refine ⟨3 + fuel, next, enter.trans steps, mem, fun name safe => ?_⟩
      refine (frame name (fun b member => safe b ?_)).trans (keep name safe)
      simp [VeIR.Dispatch.blocks, l, member]
    · let r := VeIR.Dispatch.rightLabel label
      have haveRight : ∀ b ∈ right.blocks r, blocks[b.label]? = some b := by
        intro b mem
        apply present b
        simp [VeIR.Dispatch.blocks, r, mem]
      have selected : blocks[r]? = some (right.entryBlock r) := by
        have member : right.entryBlock r ∈ right.blocks r := by rw [VeIR.Dispatch.blocks.eq_def]; exact List.mem_cons_self
        have labelEq : (right.entryBlock r).label = r := by cases right <;> rfl
        simpa only [labelEq] using haveRight _ member
      have childArgs : (right.entryBlock r).args = [] := by cases right <;> rfl
      have childDest : blocks[right.route key]? = some destination := by
        simpa [VeIR.Dispatch.route, evalPred, low] using found
      obtain ⟨fuel, next, steps, mem, frame⟩ := ihRight r withTest haveRight testRead childDest
      have enter := select _ (by simpa only [low, ite_false] using selected) childArgs
      refine ⟨3 + fuel, next, enter.trans steps, mem, fun name safe => ?_⟩
      refine (frame name (fun b member => safe b ?_)).trans (keep name safe)
      simp [VeIR.Dispatch.blocks, r, member]

/-- The zero-based continuation index selects a block in `body.resumes`.
    No allocation or backing cell changes during dispatch. -/
theorem veir_access_resume_steps (blocks : Blocks) (returns : Nat) (resumes : Array String)
    (st : VeIRCore.State) (key : UInt64) (target : String) (dest : VeIRCore.Block)
    (limit : resumes.size < 2^64)
    (present : ∀ b ∈ (VeIR.Dispatch.build resumes 0 resumes.size).blocks "dispatch", blocks[b.label]? = some b)
    (resume : st.integer w64 (VeIR.intRef "%resume") = .ok key)
    (index : resumes[key.toNat]? = some target)
    (found : blocks[target]? = some dest) (args : dest.args = []) :
    let tree := VeIR.Dispatch.build resumes 0 resumes.size
    ∃ fuel next, Steps blocks returns ⟨tree.entryBlock "dispatch", 0, st⟩ fuel ⟨dest, 0, next⟩ ∧
      next.memory = st.memory ∧ ∀ name, DispatchPreserved tree "dispatch" name → next.values[name]? = st.values[name]? := by
  obtain ⟨inside, _⟩ := Array.getElem?_eq_some_iff.mp index
  have chose := veir_dispatchTree_sound resumes 0 resumes.size key (Nat.zero_le _) inside (Nat.le_refl _) limit
  rw [index] at chose
  exact veir_dispatch_steps_frame blocks returns _ "dispatch" st key dest present resume (by rwa [chose]) args

/-- In the nonempty-layout access block, all six argument bindings reach
    `region0` without a memory operation. -/
theorem veir_access_region_entry_steps (blocks : Blocks) (returns : Nat) (st : VeIRCore.State)
    (region : VeIRCore.Block) (found : blocks["region0"]? = some region) (noArgs : region.args = []) :
    let access : VeIRCore.Block := ⟨"access", [VeIR.intRef "%address", VeIR.intRef "%data",
      VeIR.intRef "%width", VeIR.intRef "%little", VeIR.intRef "%op", VeIR.intRef "%resume"],
      #[], .br ⟨"region0", []⟩⟩
    Steps blocks returns ⟨access, 0, st⟩ 1 ⟨region, 0, st⟩ := by
  exact .next (step_empty_branch rfl rfl found noArgs) (.refl _)

/-- A missing source byte has a zero initialization flag. On the emitted
    `getByte` guard this reaches `trap` without attempting the data load. -/
theorem veir_access_uninitialized_steps (layout : MemoryLayout) (mem : Memory)
    (blocks : Blocks) (returns : Nat) (st : VeIRCore.State) (trap : VeIRCore.Block)
    (region : Nat) (r : MemRegion) (regionAt : layout.regions[region]? = some r)
    (off : Nat) (inside : off < r.size) (missing : mem[r.base + off.toUInt64]? = none)
    (agrees : MemoryMatches layout mem st)
    (initPtr flag test one : Ref) (initAlloc : Allocation) (ready : String)
    (pointer : st.pointer initPtr = .ok ⟨.byteInit,
      (((layout.regions.take region).foldl (fun size r => size + r.size) 0 + off : Nat) : Int)⟩)
    (allocated : st.memory[Buffer.byteInit]? = some initAlloc) (elem : initAlloc.elem = .i8)
    (bounded : (layout.regions.take region).foldl (fun size r => size + r.size) 0 + off < initAlloc.size)
    (flagTyped : flag.ty = .int w8) (testTyped : test.ty = .int w1) (distinct : flag.name ≠ one.name)
    (oneValue : st.integer w8 one = .ok 1) (found : blocks["trap"]? = some trap) (noArgs : trap.args = []) :
    let getByte : VeIRCore.Block := ⟨"getByte", [], #[.bind flag.name (.load .i8 initPtr),
      .bind test.name (.icmp .eq w8 flag one)], .condBr test ⟨ready, []⟩ ⟨"trap", []⟩⟩
    ∃ next, Steps blocks returns ⟨getByte, 0, st⟩ 3 ⟨trap, 0, next⟩ ∧ next.memory = st.memory := by
  let flat := (layout.regions.take region).foldl (fun size r => size + r.size) 0 + off
  have zero : backingCell st .byteInit flat = some 0 := by
    simpa only [flat, missing, Option.isSome_none, Bool.false_eq_true, ite_false] using
      (agrees region r regionAt off inside).1
  exact veir_initialized_prefix blocks returns _ initPtr one flag test .byteInit flat initAlloc 0 ready "trap" trap
    flagTyped testTyped distinct oneValue pointer allocated elem bounded zero rfl rfl rfl rfl (by simpa using found) noArgs

end Silmaril.Proofs.Machine.BNIL.VeIRSound
