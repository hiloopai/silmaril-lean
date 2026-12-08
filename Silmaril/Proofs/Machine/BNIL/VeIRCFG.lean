module

public import Silmaril.Proofs.Machine.BNIL.VeIRMemory
public import Silmaril.Proofs.Machine.BNIL.VeIRBuilder

public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

theorem veir_dispatchTree_sound (resumes : Array String) (lo hi : Nat) (key : UInt64)
    (hlo : lo ≤ key.toNat) (hhi : key.toNat < hi) (hsize : hi ≤ resumes.size)
    (h64 : hi < 2^64) :
    (VeIR.Dispatch.build resumes lo hi).route key = resumes[key.toNat]?.getD "trap" := by
  rw [VeIR.Dispatch.build]
  split
  · rename_i h
    rw [VeIR.Dispatch.route, show lo = key.toNat by omega]
  · rename_i h
    let mid := (lo + hi) / 2
    have hmid : (lo + hi) / 2 < 2^64 := by omega
    simp only [VeIR.Dispatch.route, evalPred, UInt64.lt_iff_toNat_lt, veir_toNat_of_lt hmid]
    by_cases hkey : key.toNat < mid
    · have h₁ := veir_dispatchTree_sound resumes lo mid key hlo hkey (by dsimp [mid]; omega) hmid
      simpa [mid, hkey] using h₁
    · have h₂ := veir_dispatchTree_sound resumes mid hi key (by omega) hhi hsize h64
      simpa [mid, hkey] using h₂
termination_by hi - lo
decreasing_by all_goals omega

private theorem insertBlock_result (blocks : Blocks) (b : VeIRCore.Block) (out : Blocks)
    (h : insertBlock blocks b = .ok out) : blocks[b.label]? = none ∧ out = blocks.insert b.label b := by
  unfold insertBlock at h
  rw [Std.HashMap.contains_eq_isSome_getElem?] at h
  cases looked : blocks[b.label]? with
  | none =>
    rw [looked] at h
    exact ⟨rfl, (Except.ok.inj h).symm⟩
  | some b' =>
    rw [looked] at h
    change Except.error _ = Except.ok _ at h
    contradiction

private theorem insertBlock_fresh (blocks : Blocks) (b : VeIRCore.Block) (h : blocks[b.label]? = none) :
    insertBlock blocks b = .ok (blocks.insert b.label b) := by
  unfold insertBlock
  rw [Std.HashMap.contains_eq_isSome_getElem?, h]
  rfl

private theorem foldBlocks_preserves (input out : Blocks) (todo : List VeIRCore.Block) (name : String) (b : VeIRCore.Block)
    (lookup : input[name]? = some b) (h : todo.foldlM insertBlock input = .ok out) :
    out[name]? = some b := by
  induction todo generalizing input with
  | nil =>
    have equal : input = out := Except.ok.inj h
    subst out
    exact lookup
  | cons first rest ih =>
    rw [List.foldlM_cons] at h
    cases q : insertBlock input first with
    | error msg => simp [q, bind, Except.bind] at h
    | ok next =>
      obtain ⟨empty, rfl⟩ := insertBlock_result _ _ _ q
      have ne : first.label ≠ name := by
        intro he
        rw [he, lookup] at empty
        contradiction
      apply ih (input.insert first.label first)
      · simp [Std.HashMap.getElem?_insert, ne, lookup]
      · simpa [q, bind, Except.bind] using h

private theorem foldBlocks_member (input out : Blocks) (todo : List VeIRCore.Block) (b : VeIRCore.Block)
    (mem : b ∈ todo) (h : todo.foldlM insertBlock input = .ok out) :
    out[b.label]? = some b := by
  induction todo generalizing input with
  | nil => contradiction
  | cons first rest ih =>
    rw [List.foldlM_cons] at h
    cases q : insertBlock input first with
    | error msg => simp [q, bind, Except.bind] at h
    | ok next =>
      have cont : rest.foldlM insertBlock next = .ok out := by
        simpa [q, bind, Except.bind] using h
      rcases List.mem_cons.mp mem with rfl | hmem
      · obtain ⟨_, rfl⟩ := insertBlock_result _ _ _ q
        exact foldBlocks_preserves _ _ _ _ _ (by simp) cont
      · exact ih next hmem cont

private theorem foldBlocks_none (input out : Blocks) (todo : List VeIRCore.Block) (key : String)
    (lookup : input[key]? = none) (absent : key ∉ todo.map (·.label))
    (h : todo.foldlM insertBlock input = .ok out) : out[key]? = none := by
  induction todo generalizing input with
  | nil =>
    have equal : input = out := Except.ok.inj h
    subst out
    exact lookup
  | cons first rest ih =>
    rw [List.foldlM_cons] at h
    cases q : insertBlock input first with
    | error msg => simp [q, bind, Except.bind] at h
    | ok next =>
      obtain ⟨_, rfl⟩ := insertBlock_result _ _ _ q
      have ne : first.label ≠ key := fun he => absent (by simp [he])
      apply ih (input.insert first.label first)
      · simp [Std.HashMap.getElem?_insert, ne, lookup]
      · exact fun hmem => absent (by simp [hmem])
      · simpa [q, bind, Except.bind] using h

private theorem foldBlocks_success (input : Blocks) (todo : List VeIRCore.Block)
    (unique : (todo.map (·.label)).Nodup)
    (unused : ∀ b ∈ todo, input[b.label]? = none) :
    ∃ out, todo.foldlM insertBlock input = .ok out := by
  induction todo generalizing input with
  | nil => exact ⟨input, rfl⟩
  | cons first rest ih =>
    obtain ⟨ne, tail⟩ := List.nodup_cons.mp unique
    have avail (b : VeIRCore.Block) (mem : b ∈ rest) : (input.insert first.label first)[b.label]? = none := by
      have different : first.label ≠ b.label := by
        intro h
        exact ne (List.mem_map.mpr ⟨b, mem, h.symm⟩)
      simp [Std.HashMap.getElem?_insert, different, unused b (List.mem_cons_of_mem _ mem)]
    obtain ⟨out, builds⟩ := ih (input.insert first.label first) tail avail
    have firstFree := unused first List.mem_cons_self
    exact ⟨out, by simp [List.foldlM_cons, insertBlock_fresh _ _ firstFree, builds, bind, Except.bind]⟩

private theorem foldBlocks_old_unused (input out : Blocks) (todo : List VeIRCore.Block) (name : String) (b : VeIRCore.Block)
    (lookup : input[name]? = some b) (h : todo.foldlM insertBlock input = .ok out) :
    name ∉ todo.map (·.label) := by
  induction todo generalizing input with
  | nil => simp
  | cons first rest ih =>
    rw [List.foldlM_cons] at h
    cases q : insertBlock input first with
    | error msg => simp [q, bind, Except.bind] at h
    | ok next =>
      obtain ⟨empty, rfl⟩ := insertBlock_result _ _ _ q
      have ne : first.label ≠ name := by
        intro he
        rw [he, lookup] at empty
        contradiction
      have keep : (input.insert first.label first)[name]? = some b := by
        simp [Std.HashMap.getElem?_insert, ne, lookup]
      exact fun hmem => (List.mem_cons.mp hmem).elim (fun eq => ne eq.symm)
        (ih _ keep (by simpa [q, bind, Except.bind] using h))

private theorem foldBlocks_unique (input out : Blocks) (todo : List VeIRCore.Block)
    (h : todo.foldlM insertBlock input = .ok out) : (todo.map (·.label)).Nodup := by
  induction todo generalizing input with
  | nil => simp
  | cons first rest ih =>
    rw [List.foldlM_cons] at h
    cases q : insertBlock input first with
    | error msg => simp [q, bind, Except.bind] at h
    | ok next =>
      obtain ⟨_, rfl⟩ := insertBlock_result _ _ _ q
      have cont := (show rest.foldlM insertBlock (input.insert first.label first) = .ok out by
        simpa [q, bind, Except.bind] using h)
      exact List.nodup_cons.mpr ⟨foldBlocks_old_unused _ _ _ _ first (by simp) cont, ih _ cont⟩

/-- Successful construction of the interpreter's block map implies unique
    labels. Every original block keeps its body and terminator. -/
theorem veir_buildBlockMap_sound (source : Array VeIRCore.Block) (out : Blocks)
    (h : buildBlockMap source = .ok out) :
    (source.toList.map (·.label)).Nodup ∧
    (∀ b ∈ source.toList, out[b.label]? = some b) ∧
    (∀ name ∉ source.toList.map (·.label), out[name]? = none) :=
  ⟨foldBlocks_unique {} _ _ h, fun b mem => foldBlocks_member {} _ _ b mem h,
    fun name absent => foldBlocks_none {} _ _ name (by simp) absent h⟩

theorem veir_buildBlockMap_complete (source : Array VeIRCore.Block)
    (unique : (source.toList.map (·.label)).Nodup) :
    ∃ out, buildBlockMap source = .ok out :=
  foldBlocks_success {} _ unique (fun _ _ => by simp)

private theorem insertDefinition_fresh {seen out : Std.HashSet String} {name : String}
    (added : insertDefinition seen name = .ok out) : name ∉ seen ∧ out = seen.insert name := by
  by_cases duplicate : name ∈ seen
  · simp [insertDefinition, duplicate] at added
  · exact ⟨duplicate, (by simpa [insertDefinition, duplicate, eq_comm] using added)⟩

private theorem foldDefinitions_sound (names : List String) (seen out : Std.HashSet String)
    (added : names.foldlM insertDefinition seen = .ok out) :
    names.Nodup ∧ ∀ name ∈ names, name ∉ seen := by
  induction names generalizing seen with
  | nil => simp
  | cons first rest ih =>
    rw [List.foldlM_cons] at added
    cases addedFirst : insertDefinition seen first with
    | error msg => simp [addedFirst, bind, Except.bind] at added
    | ok next =>
      obtain ⟨fresh, rfl⟩ := insertDefinition_fresh addedFirst
      obtain ⟨unique, unused⟩ := ih _ (by simpa [addedFirst, bind, Except.bind] using added)
      refine ⟨List.nodup_cons.mpr ⟨fun mem => unused first mem Std.HashSet.mem_insert_self, unique⟩, ?_⟩
      intro name mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact fresh
      · exact fun used => unused name later (Std.HashSet.mem_insert.mpr (.inr used))

theorem veir_checkDefinitions_sound (blocks : Array VeIRCore.Block) (out : Std.HashSet String)
    (checked : checkDefinitions blocks = .ok out) :
    (blocks.toList.flatMap VeIRCore.Block.definitions).Nodup :=
  (foldDefinitions_sound _ _ _ checked).1

private theorem mapIdxM_go_at {α β : Type} (f : Nat → α → Except String β)
    (xs : List α) (acc : Array β) (out : List β) (h : List.mapIdxM.go f xs acc = .ok out) :
    (∀ i < acc.size, out[i]? = acc[i]?) ∧
    (∀ j x, xs[j]? = some x → ∃ y, f (acc.size + j) x = .ok y ∧ out[acc.size + j]? = some y) := by
  induction xs generalizing acc with
  | nil =>
    have eq : acc.toList = out := Except.ok.inj h
    subst out
    exact ⟨fun _ _ => Array.getElem?_toList, by simp⟩
  | cons x xs ih =>
    rw [List.mapIdxM.go] at h
    obtain ⟨y, hy, rest⟩ := veir_except_bind_ok h
    obtain ⟨keep, later⟩ := ih (acc.push y) rest
    refine ⟨fun i small => ?_, fun j a lookup => ?_⟩
    · rw [keep i (by simp; omega), Array.getElem?_push_lt small, Array.getElem?_eq_getElem small]
    · cases j with
      | zero =>
        cases Option.some.inj lookup
        exact ⟨y, hy, by rw [Nat.add_zero, keep _ (by simp), Array.getElem?_push_size]⟩
      | succ j =>
        rw [List.getElem?_cons_succ] at lookup
        obtain ⟨w, eval, look⟩ := later j a lookup
        rw [Array.size_push] at eval look
        refine ⟨w, ?_⟩
        simpa only [show acc.size + 1 + j = acc.size + (j + 1) by omega] using And.intro eval look

private theorem mapIdxM_at {α β : Type} (f : Nat → α → Except String β) (xs : Array α) (out : Array β)
    (h : xs.mapIdxM f = .ok out) (i : Nat) (x : α) (lookup : xs[i]? = some x) :
    ∃ y, f i x = .ok y ∧ out[i]? = some y := by
  have hList : xs.toList.mapIdxM f = .ok out.toList := by
    rw [← Array.toList_mapIdxM, h]
    rfl
  obtain ⟨y, hy, indexed⟩ := (mapIdxM_go_at f xs.toList #[] out.toList hList).2 i x
    (by simpa only [Array.getElem?_toList] using lookup)
  exact ⟨y, by simpa only [Array.size_empty, Nat.zero_add] using hy, by simpa only [Array.getElem?_toList, Array.size_empty, Nat.zero_add] using indexed⟩

/-- Assembly preserves block order and instructions. Entry constant hoisting
    is the only change to an existing block body. -/
theorem veir_finishModule_block (setup body : VeIR.Output) (m : VeIRModule) (n i : Nat)
    (b : VeIR.DraftBlock) (term : Terminator)
    (finished : VeIR.finishModule setup body n = .ok m)
    (lookup : (setup.blocks ++ body.blocks)[i]? = some b) (terminated : b.term = some term) :
    m.blocks[i]? = some ⟨b.label, b.args, if i == 0 then setup.constantDecls ++ b.body else b.body, term⟩ := by
  unfold VeIR.finishModule at finished
  obtain ⟨source, assembled, rest⟩ := veir_except_bind_ok finished
  obtain ⟨_, _, rest⟩ := veir_except_bind_ok rest
  obtain ⟨_, _, finalized⟩ := veir_except_bind_ok rest
  change Except.ok (⟨source, n⟩ : VeIRModule) = .ok m at finalized
  cases Except.ok.inj finalized
  obtain ⟨result, eval, found⟩ := mapIdxM_at _ _ _ assembled i b lookup
  rw [terminated] at eval
  cases Except.ok.inj eval
  exact found

/-- Instructions emitted into a body block remain at the same indices after
    later lowering and assembly. If the block was already closed, its final
    terminator also survives. Header constant hoisting affects only entry. -/
theorem veir_finish_body_prefix (draft setup body : VeIR.Output) (m : VeIRModule)
    (n index : Nat) (b : VeIR.DraftBlock) (blocks : Blocks)
    (header : 0 < setup.blocks.size) (extendsOutput : OutputExtends draft body)
    (found : draft.blocks[index]? = some b)
    (finished : VeIR.finishModule setup body n = .ok m)
    (mapped : buildBlockMap m.blocks = .ok blocks) :
    ∃ target, blocks[b.label]? = some target ∧ target.args = b.args ∧
      (∀ (i : Nat) (instr : Instruction), b.body[i]? = some instr → target.body[i]? = some instr) ∧
      (∀ term, b.term = some term → target = ⟨b.label, b.args, b.body, term⟩) := by
  obtain ⟨final, lookup, ext⟩ := extendsOutput.blocks index b found
  let i := setup.blocks.size + index
  have lookupFinal : (setup.blocks ++ body.blocks)[i]? = some final := by
    rw [Array.getElem?_append_right (by dsimp [i]; omega)]
    simpa [i] using lookup
  have closed : ∃ term, final.term = some term := by
    unfold VeIR.finishModule at finished
    obtain ⟨source, assembled, _⟩ := veir_except_bind_ok finished
    obtain ⟨result, run, present⟩ := mapIdxM_at _ _ _ assembled i final lookupFinal
    cases eq : final.term with
    | none => simp [eq] at run
    | some term => exact ⟨term, rfl⟩
  obtain ⟨term, terminated⟩ := closed
  have indexNonzero : i ≠ 0 := by dsimp [i]; omega
  let target : VeIRCore.Block := ⟨final.label, final.args, final.body, term⟩
  have targetAt : m.blocks[i]? = some target := by
    simpa only [beq_iff_eq, indexNonzero, ite_false] using
      (veir_finishModule_block setup body m n i final term finished lookupFinal terminated)
  have targetIn : target ∈ m.blocks.toList := by
    have targetList : m.blocks.toList[i]? = some target := by simpa using targetAt
    exact List.mem_of_getElem? targetList
  have inMap := (veir_buildBlockMap_sound _ _ mapped).2.1 target targetIn
  refine ⟨target, ?_, ext.args, ?_, ?_⟩
  · change blocks[final.label]? = some target at inMap
    simpa only [ext.label] using inMap
  · intro j instr atDraft
    have atList : b.body.toList[j]? = some instr := by simpa using atDraft
    have jBound : j < b.body.toList.length := List.getElem?_eq_some_iff.mp atList |>.1
    rcases ext.body with ⟨suffix, extended⟩
    have atFinal : final.body.toList[j]? = some instr := by
      rw [← extended, List.getElem?_append_left jBound]
      exact atList
    change final.body[j]? = some instr
    simpa using atFinal
  · intro closedTerm wasClosed
    have same := ext.closed (by simp [wasClosed])
    rw [same, wasClosed] at terminated
    dsimp [target]
    rw [same, (Option.some.inj terminated).symm]

/-- Every block contributed by the dispatch emitter is retained verbatim
    in the module's block map once assembly succeeds. -/
theorem veir_finishModule_dispatch (setup body : VeIR.Output) (before after : Array VeIR.DraftBlock)
    (n : Nat) (m : VeIRModule) (label : String) (tree : VeIR.Dispatch) (blocks : Blocks)
    (header : 0 < setup.blocks.size)
    (emitted : body.blocks = before ++ tree.draftBlocks label ++ after)
    (finished : VeIR.finishModule setup body n = .ok m) (mapped : buildBlockMap m.blocks = .ok blocks) :
    ∀ b ∈ tree.blocks label, blocks[b.label]? = some b := by
  intro b mem
  obtain ⟨i, bound, atIndex⟩ := List.mem_iff_getElem.mp mem
  let draft := (⟨b.label, b.args, b.body, some b.term⟩ : VeIR.DraftBlock)
  have draftAt : (tree.draftBlocks label)[i]? = some draft := by
    rw [VeIR.Dispatch.draftBlocks, Array.getElem?_map, List.getElem?_toArray,
      List.getElem?_eq_getElem bound, atIndex]
    rfl
  let index := setup.blocks.size + (before.size + i)
  have inPrefix : before.size + i < (before ++ tree.draftBlocks label).size := by
    have count : (tree.draftBlocks label).size = (tree.blocks label).length := by
      simp [VeIR.Dispatch.draftBlocks]
    rw [Array.size_append, count]
    omega
  have inBody : (setup.blocks ++ body.blocks)[index]? = some draft := by
    rw [Array.getElem?_append_right (by dsimp [index]; omega)]
    rw [show index - setup.blocks.size = before.size + i by dsimp [index]; omega, emitted]
    rw [Array.getElem?_append_left inPrefix, Array.getElem?_append_right (by omega)]
    simpa using draftAt
  have exactBlock := veir_finishModule_block setup body m n index draft b.term finished inBody rfl
  have nonzero : index ≠ 0 := by dsimp [index]; omega
  have kept : m.blocks[index]? = some b := by
    cases b
    simpa [nonzero, draft] using exactBlock
  have mem := List.mem_of_getElem? (Array.getElem?_toList.trans kept)
  exact (veir_buildBlockMap_sound _ _ mapped).2.1 b mem

/-- A successfully lowered module has unique labels and SSA definitions. Its
    executable block map resolves each label to precisely the emitted block. -/
theorem veir_finishModule_namespace (setup body : VeIR.Output) (returnCount : Nat) (m : VeIRModule)
    (finished : VeIR.finishModule setup body returnCount = .ok m) :
    ∃ blocks, buildBlockMap m.blocks = .ok blocks ∧
      (m.blocks.toList.map (·.label)).Nodup ∧
      (m.blocks.toList.flatMap VeIRCore.Block.definitions).Nodup ∧
      (∀ b ∈ m.blocks.toList, blocks[b.label]? = some b) := by
  unfold VeIR.finishModule at finished
  obtain ⟨source, _, rest⟩ := veir_except_bind_ok finished
  obtain ⟨blocks, build, rest⟩ := veir_except_bind_ok rest
  obtain ⟨names, checked, finalized⟩ := veir_except_bind_ok rest
  change Except.ok (⟨source, returnCount⟩ : VeIRModule) = .ok m at finalized
  cases Except.ok.inj finalized
  exact ⟨blocks, build, (veir_buildBlockMap_sound _ _ build).1,
    veir_checkDefinitions_sound _ names checked, (veir_buildBlockMap_sound _ _ build).2.1⟩

/-- The exact admission facts checked by the active lowering, including its
    static call graph, encoding limits and the actual assembled module. -/
theorem translate_ok {c : VeIR.Plan.Config} {m : VeIRModule}
    (lowered : VeIR.Plan.translate c = .ok m) :
    c.layout.valid = true ∧ c.size < 2^60 ∧ c.calls.length < 2^55 ∧
    c.p.validate = .ok () ∧ VeIR.Plan.checkSites c = true ∧
    VeIR.Plan.assemble c.size c.output "boot" (VeIR.Plan.graph c) = .ok m := by
  unfold VeIR.Plan.translate at lowered
  by_cases valid : c.layout.valid = true
  · simp only [valid, ite_true] at lowered
    by_cases fits : (decide (c.calls.length < 2^55) && decide (c.size < 2^60)) = true
    · simp only [fits, ite_true] at lowered
      obtain ⟨⟨⟩, checked, rest⟩ := veir_except_bind_ok lowered
      simp only [Bool.and_eq_true, decide_eq_true_eq] at fits
      by_cases sites : VeIR.Plan.checkSites c = true
      · exact ⟨valid, fits.2, fits.1, checked, sites, by simpa only [sites, ite_true] using rest⟩
      · simp only [sites] at rest
        cases rest
    · simp only [fits] at lowered
      cases lowered
  · simp only [valid] at lowered
    cases lowered

/-- The printer and interpreter share the checked SSA and block namespaces. -/
theorem veir_lower_namespace (p : Program) (layout : MemoryLayout) (calls : List Invocation)
    (capacity : Nat) (m : VeIRModule) (lowered : VeIR.lower p layout calls capacity = .ok m) :
    ∃ blocks, buildBlockMap m.blocks = .ok blocks ∧
      (m.blocks.toList.map (·.label)).Nodup ∧
      (m.blocks.toList.flatMap VeIRCore.Block.definitions).Nodup ∧
      (∀ b ∈ m.blocks.toList, blocks[b.label]? = some b) := by
  obtain ⟨_, _, _, _, _, assembled⟩ := translate_ok lowered
  unfold VeIR.Plan.assemble at assembled
  obtain ⟨blocks, build, rest⟩ := veir_except_bind_ok assembled
  obtain ⟨names, checked, finalized⟩ := veir_except_bind_ok rest
  cases Except.ok.inj finalized
  exact ⟨blocks, build, (veir_buildBlockMap_sound _ _ build).1,
    veir_checkDefinitions_sound _ names checked, (veir_buildBlockMap_sound _ _ build).2.1⟩

/-- Returning the same wire is stable under increasing the evaluator's fuel. -/
theorem veir_execFrom_moreFuel (blocks : Blocks) (n fuel extra : Nat) (frame : VeIRCore.Frame)
    (wire : List UInt64) (h : execFrom blocks n fuel frame = .ok wire) :
    execFrom blocks n (fuel + extra) frame = .ok wire := by
  induction fuel generalizing frame with
  | zero => simp [execFrom] at h
  | succ fuel ih =>
    rw [Nat.succ_add, execFrom]
    rw [execFrom] at h
    cases he : step blocks n frame with
    | error error => simp [he, bind, Except.bind] at h
    | ok result =>
      cases result with
      | done w => simpa [he, bind, Except.bind] using h
      | next frame' => exact ih frame' (by simpa [he, bind, Except.bind] using h)

/-- The executed `cond_br` only resolves operands of the selected edge.
    This is the primitive used to keep an unevaluated arm of BNIL select lazy. -/
theorem veir_condBr_selected (blocks : Blocks) (n : Nat) (frame : VeIRCore.Frame)
    (cond : Ref) (yes no : Edge) (bit : UInt64)
    (endOfBody : frame.block.body[frame.index]? = none)
    (term : frame.block.term = .condBr cond yes no)
    (condition : frame.state.integer w1 cond = .ok bit) :
    step blocks n frame =
      (transfer blocks frame.state (if bit != 0 then yes else no)).map Step.next := by
  simp [step, endOfBody, term, condition, bind, Except.bind]
  cases transfer blocks frame.state (if bit != 0 then yes else no) <;> rfl

/-- A finite CFG prefix consisting entirely of successful evaluator steps. -/
inductive Steps (blocks : Blocks) (returns : Nat) : VeIRCore.Frame → Nat → VeIRCore.Frame → Prop
  | refl (frame : VeIRCore.Frame) : Steps blocks returns frame 0 frame
  | next {frame mid last : VeIRCore.Frame} {fuel : Nat}
      (stepOk : step blocks returns frame = .ok (.next mid))
      (rest : Steps blocks returns mid fuel last) : Steps blocks returns frame (fuel + 1) last

theorem Steps.trans {blocks : Blocks} {returns f g : Nat} {first mid last : VeIRCore.Frame}
    (prefixSteps : Steps blocks returns first f mid) (suffixSteps : Steps blocks returns mid g last) :
    Steps blocks returns first (f + g) last := by
  induction prefixSteps with
  | refl => simpa using suffixSteps
  | next one _ ih =>
    rw [Nat.succ_add]
    exact .next one (ih suffixSteps)

theorem Steps.execFrom {blocks : Blocks} {returns fuel rest : Nat} {first last : VeIRCore.Frame}
    (prefixSteps : Steps blocks returns first fuel last) {wire : List UInt64}
    (finish : execFrom blocks returns rest last = .ok wire) :
    execFrom blocks returns (fuel + rest) first = .ok wire := by
  induction prefixSteps with
  | refl => simpa using finish
  | next one more ih =>
    rw [Nat.succ_add, VeIRCore.execFrom]
    simpa [one, bind, Except.bind] using ih finish

/-- Compose a UB-free CFG prefix and its return with the module entry point. -/
theorem veir_exec_of_steps (m : VeIRModule) (blocks : Blocks) (entry : VeIRCore.Block)
    (initial terminal : VeIRCore.Frame) (fuel : Nat) (wire : List UInt64)
    (mapped : buildBlockMap m.blocks = .ok blocks) (first : m.blocks[0]? = some entry)
    (entered : transfer blocks {} ⟨entry.label, []⟩ = .ok initial)
    (steps : Steps blocks m.returnCount initial fuel terminal)
    (finished : step blocks m.returnCount terminal = .ok (.done wire)) :
    exec m (fuel + 1) = .ok wire := by
  have lastStep : execFrom blocks m.returnCount 1 terminal = .ok wire := by
    simp [execFrom, finished, bind, Except.bind]
    rfl
  simp [exec, mapped, first, entered, bind, Except.bind]
  exact steps.execFrom lastStep

private theorem evalOp_preserves_values (s : VeIRCore.State) (op : Op) (v : Value) (next : VeIRCore.State)
    (executed : evalOp s op = .ok (v, next)) : next.values = s.values := by
  cases op <;> simp only [evalOp] at executed
  all_goals repeat' first
    | (obtain ⟨_, _, executed⟩ := veir_except_bind_ok executed)
    | (split at executed <;> try contradiction)
  all_goals cases Except.ok.inj executed; rfl

def instructionDefinitions : Instruction → List String
  | .bind name _ => [name]
  | .store .. => []

/-- A store changes only memory. A binding changes only its named result,
    including when the underlying operation also updates an allocation. -/
theorem veir_execInstruction_frame (s next : VeIRCore.State) (instr : Instruction) (name : String)
    (executed : execInstruction s instr = .ok next) (outside : name ∉ instructionDefinitions instr) :
    next.values[name]? = s.values[name]? := by
  cases instr with
  | bind dst op =>
    rw [execInstruction] at executed
    obtain ⟨⟨v, state⟩, run, result⟩ := veir_except_bind_ok executed
    cases Except.ok.inj result
    simp only [instructionDefinitions, List.mem_singleton] at outside
    rw [Std.HashMap.getElem?_insert, evalOp_preserves_values s op v state run]
    simp [Ne.symm outside]
  | store elem value ptr =>
    rw [execInstruction] at executed
    obtain ⟨_, _, executed⟩ := veir_except_bind_ok executed
    obtain ⟨_, _, executed⟩ := veir_except_bind_ok executed
    obtain ⟨_, _, result⟩ := veir_except_bind_ok executed
    cases Except.ok.inj result
    rfl

private def bindOne (values : Std.HashMap String Value) (binding : Ref × Value) :
    Except String (ForInStep (Std.HashMap String Value)) := do
  let (arg, value) := binding
  unless arg.ty = value.ty do throw "LLVM UB: block argument type mismatch"
  return .yield (values.insert arg.name value)

private theorem bindArguments_frame (bindings : List (Ref × Value)) (values out : Std.HashMap String Value)
    (executed : forIn bindings values (fun pair vals => bindOne vals pair) = .ok out)
    (name : String) (outside : ∀ binding ∈ bindings, binding.1.name ≠ name) :
    out[name]? = values[name]? := by
  induction bindings generalizing values with
  | nil => cases Except.ok.inj executed; rfl
  | cons binding rest ih =>
    rw [List.forIn_cons] at executed
    obtain ⟨result, run, tail⟩ := veir_except_bind_ok executed
    have one := outside binding List.mem_cons_self
    rcases binding with ⟨arg, value⟩
    by_cases typed : arg.ty = value.ty
    · have eq : result = .yield (values.insert arg.name value) := by
        simpa [bindOne, typed, pure, Except.pure, eq_comm] using run
      subst result
      have keep := ih _ tail (fun pair mem => outside pair (List.mem_cons_of_mem _ mem))
      simpa [Std.HashMap.getElem?_insert, one] using keep
    · simp [bindOne, typed, bind, Except.bind] at run

/-- Edge operands are read from the predecessor state. Only the selected
    destination's block arguments can subsequently change SSA lookups. -/
theorem veir_transfer_frame (blocks : Blocks) (s : VeIRCore.State) (edge : Edge) (next : VeIRCore.Frame)
    (entered : transfer blocks s edge = .ok next) (name : String) (outside : name ∉ next.block.args.map (·.name)) :
    next.state.values[name]? = s.values[name]? := by
  unfold transfer at entered
  split at entered <;> try contradiction
  obtain ⟨args, _, tail⟩ := veir_except_bind_ok entered
  split at tail <;> try contradiction
  obtain ⟨values, installed, final⟩ := veir_except_bind_ok tail
  cases Except.ok.inj final
  apply bindArguments_frame _ _ _ installed name
  intro binding mem same
  exact outside (List.mem_map.mpr ⟨binding.1, (List.of_mem_zip mem).1, same⟩)

/-- Names that can be bound by one successful nonterminal step. A block transfer
    can rebind the target's arguments on each traversal of a loop. -/
def stepDefinitions (before after : VeIRCore.Frame) : List String :=
  match before.block.body[before.index]? with
  | some instr => instructionDefinitions instr
  | none => after.block.args.map (·.name)

theorem veir_step_frame (blocks : Blocks) (returns : Nat) (before after : VeIRCore.Frame)
    (executed : step blocks returns before = .ok (.next after)) (name : String)
    (outside : name ∉ stepDefinitions before after) : after.state.values[name]? = before.state.values[name]? := by
  unfold step at executed
  by_cases active : before.block.body[before.index]?.isSome
  · have body := Option.isSome_iff_exists.mp active
    obtain ⟨instr, actual⟩ := body
    simp only [actual] at executed
    obtain ⟨newState, run, result⟩ := veir_except_bind_ok executed
    cases Step.next.inj (Except.ok.inj result)
    exact veir_execInstruction_frame _ _ _ name run (by simpa [stepDefinitions, actual] using outside)
  · have absent : before.block.body[before.index]? = none := by
      cases found : before.block.body[before.index]?
      · rfl
      · simp [found] at active
    simp only [absent] at executed
    have different : name ∉ after.block.args.map (·.name) := by simpa [stepDefinitions, absent] using outside
    cases term : before.block.term with
    | br edge =>
      rw [term] at executed
      obtain ⟨frame, run, result⟩ := veir_except_bind_ok executed
      cases Step.next.inj (Except.ok.inj result)
      exact veir_transfer_frame _ _ _ _ run name different
    | condBr cond yes no =>
      rw [term] at executed
      obtain ⟨_, _, rest⟩ := veir_except_bind_ok executed
      obtain ⟨frame, run, result⟩ := veir_except_bind_ok rest
      cases Step.next.inj (Except.ok.inj result)
      exact veir_transfer_frame _ _ _ _ run name different
    | ret refs =>
      rw [term] at executed
      by_cases arity : refs.length = returns
      · simp only [arity, beq_self_eq_true, ite_true] at executed
        obtain ⟨_, _, result⟩ := veir_except_bind_ok executed
        cases result
      · simp [arity, bind, Except.bind] at executed

/-- A prefix of successful evaluator steps with a declared upper bound on all
    SSA names it can bind. The bound counts edge arguments as well as binds. -/
inductive ScopedSteps (blocks : Blocks) (returns : Nat) (writes : String → Prop) :
    VeIRCore.Frame → Nat → VeIRCore.Frame → Prop
  | refl (frame : VeIRCore.Frame) : ScopedSteps blocks returns writes frame 0 frame
  | next {first mid last : VeIRCore.Frame} {fuel : Nat}
      (stepOk : step blocks returns first = .ok (.next mid))
      (allowed : ∀ name ∈ stepDefinitions first mid, writes name)
      (rest : ScopedSteps blocks returns writes mid fuel last) :
      ScopedSteps blocks returns writes first (fuel + 1) last

theorem ScopedSteps.steps {blocks : Blocks} {returns fuel : Nat} {writes : String → Prop}
    {first last : VeIRCore.Frame} (prefixSteps : ScopedSteps blocks returns writes first fuel last) :
    Steps blocks returns first fuel last := by
  induction prefixSteps with
  | refl => exact .refl _
  | next ok _ _ ih => exact .next ok ih

theorem ScopedSteps.trans {blocks : Blocks} {returns f g : Nat} {writes : String → Prop}
    {first mid last : VeIRCore.Frame} (prefixSteps : ScopedSteps blocks returns writes first f mid)
    (suffixSteps : ScopedSteps blocks returns writes mid g last) :
    ScopedSteps blocks returns writes first (f + g) last := by
  induction prefixSteps with
  | refl => simpa using suffixSteps
  | next ok allowed _ ih =>
    rw [Nat.succ_add]
    exact .next ok allowed (ih suffixSteps)

theorem ScopedSteps.frame {blocks : Blocks} {returns fuel : Nat} {writes : String → Prop}
    {first last : VeIRCore.Frame} (prefixSteps : ScopedSteps blocks returns writes first fuel last)
    (name : String) (outside : ¬writes name) : last.state.values[name]? = first.state.values[name]? := by
  induction prefixSteps with
  | refl => rfl
  | next ok allowed _ ih =>
    exact ih.trans (veir_step_frame _ _ _ _ ok name (fun mem => outside (allowed name mem)))

theorem ScopedSteps.lookup {blocks : Blocks} {returns fuel : Nat} {writes : String → Prop}
    {first last : VeIRCore.Frame} (prefixSteps : ScopedSteps blocks returns writes first fuel last)
    (ref : Ref) (outside : ¬writes ref.name) : last.state.lookup ref = first.state.lookup ref := by
  unfold VeIRCore.State.lookup
  rw [prefixSteps.frame ref.name outside]

/-- Two different blocks in a successfully lowered module cannot define the
    same SSA name. This is a static fact; a loop can execute one definition
    again, so the dynamic footprint must still record that binding. -/
theorem veir_namespace_disjoint (p : Program) (layout : MemoryLayout) (calls : List Invocation)
    (cap : Nat) (m : VeIRModule) (lowered : VeIR.lower p layout calls cap = .ok m)
    (i j : Nat) (left right : VeIRCore.Block) (atLeft : m.blocks[i]? = some left)
    (atRight : m.blocks[j]? = some right) (different : i ≠ j) (name : String)
    (protect : name ∈ left.definitions) : name ∉ right.definitions := by
  obtain ⟨_, _, _, unique, _⟩ := veir_lower_namespace p layout calls cap m lowered
  have pairs := (List.pairwise_flatMap.mp (List.nodup_iff_pairwise_ne.mp unique)).2
  rw [← Array.getElem?_toList] at atLeft atRight
  have bounds {k : Nat} {b : VeIRCore.Block} (h : m.blocks.toList[k]? = some b) : k < m.blocks.toList.length := by
    by_cases valid : k < m.blocks.toList.length
    · exact valid
    · rw [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt valid)] at h
      cases h
  have li := bounds atLeft
  have rj := bounds atRight
  rw [List.getElem?_eq_getElem li] at atLeft
  rw [List.getElem?_eq_getElem rj] at atRight
  have eql := Option.some.inj atLeft
  have eqr := Option.some.inj atRight
  intro redefined
  rcases Nat.lt_or_gt_of_ne different with lt | gt
  · have pair := List.pairwise_iff_getElem.mp pairs i j li rj lt
    rw [eql, eqr] at pair
    exact pair name protect name redefined rfl
  · have pair := List.pairwise_iff_getElem.mp pairs j i rj li gt
    rw [eqr, eql] at pair
    exact pair name redefined name protect rfl

/-- A prefix scoped to one lowered block preserves every lookup of names
    defined in a distinct block. Phis that bind other blocks' arguments must
    be counted in the scope if they execute during the prefix. -/
theorem veir_scoped_block_lookup (p : Program) (layout : MemoryLayout) (calls : List Invocation)
    (cap : Nat) (m : VeIRModule) (lowered : VeIR.lower p layout calls cap = .ok m)
    (i j : Nat) (left right : VeIRCore.Block) (atLeft : m.blocks[i]? = some left)
    (atRight : m.blocks[j]? = some right) (different : i ≠ j)
    (blocks : Blocks) (fuel : Nat) (before after : VeIRCore.Frame)
    (prefixSteps : ScopedSteps blocks m.returnCount (· ∈ right.definitions) before fuel after)
    (ref : Ref) (protect : ref.name ∈ left.definitions) : after.state.lookup ref = before.state.lookup ref :=
  prefixSteps.lookup ref (veir_namespace_disjoint p layout calls cap m lowered i j left right atLeft atRight different
    ref.name protect)

private theorem step_at_instruction {blocks : Blocks} {returns : Nat} {frame : VeIRCore.Frame}
    {instr : Instruction} {state : VeIRCore.State} (look : frame.block.body[frame.index]? = some instr)
    (executes : execInstruction frame.state instr = .ok state) :
    step blocks returns frame = .ok (.next {frame with index := frame.index + 1, state}) := by
  simp [step, look, executes, bind, Except.bind]
  rfl

private theorem step_br_empty {blocks : Blocks} {returns : Nat} {frame : VeIRCore.Frame}
    {target : String} {block : VeIRCore.Block} (endBody : frame.block.body[frame.index]? = none)
    (term : frame.block.term = .br ⟨target, []⟩) (defined : blocks[target]? = some block)
    (args : block.args = []) : step blocks returns frame = .ok (.next ⟨block, 0, frame.state⟩) := by
  simp [step, endBody, term, transfer, defined, args, bind, Except.bind]
  rfl

private theorem transfer_empty (blocks : Blocks) (s : VeIRCore.State)
    (label : String) (b : VeIRCore.Block) (defined : blocks[label]? = some b) (args : b.args = []) :
    transfer blocks s ⟨label, []⟩ = .ok ⟨b, 0, s⟩ := by
  simp [transfer, defined, args, bind, Except.bind]
  rfl

private def assignSSA (s : VeIRCore.State) (name : String) (value : Value) : VeIRCore.State :=
  {s with values := s.values.insert name value}

private theorem integer_assigned (s : VeIRCore.State) (r : Ref) (w : Width) (v : UInt64)
    (typed : r.ty = .int w) : (assignSSA s r.name (.int w v)).integer w r = .ok v := by
  simp [assignSSA, VeIRCore.State.integer, VeIRCore.State.lookup, typed,
    Value.ty, bind, Except.bind, pure, Except.pure]

private theorem integer_unaffected (s : VeIRCore.State) (name : String) (value : Value)
    (r : Ref) (w : Width) (distinct : name ≠ r.name) :
    (assignSSA s name value).integer w r = s.integer w r := by
  unfold VeIRCore.State.integer VeIRCore.State.lookup
  simp [assignSSA, Std.HashMap.getElem?_insert, distinct]

/-- Execute the three operations used by the initialization guard. Backing
    flags are defined cells even when the corresponding data is unwritten.
    The false continuation can therefore be reached through a successful
    LLVM execution of the check. -/
theorem veir_initialized_prefix (blocks : Blocks) (returns : Nat) (frame : VeIRCore.Frame)
    (ptr one flag test : Ref) (buffer : Buffer) (idx : Nat) (alloc : Allocation) (value : UInt64)
    (ready trap : String) (target : VeIRCore.Block)
    (flagTyped : flag.ty = .int w8) (testTyped : test.ty = .int w1)
    (distinct : flag.name ≠ one.name) (oneValue : frame.state.integer w8 one = .ok 1)
    (pointer : frame.state.pointer ptr = .ok ⟨buffer, (idx : Int)⟩)
    (allocated : frame.state.memory[buffer]? = some alloc) (elem : alloc.elem = .i8) (bound : idx < alloc.size)
    (cell : backingCell frame.state buffer idx = some value)
    (loadFlag : frame.block.body[frame.index]? = some (.bind flag.name (.load .i8 ptr)))
    (testFlag : frame.block.body[frame.index + 1]? = some (.bind test.name (.icmp .eq w8 flag one)))
    (endOfBody : frame.block.body[frame.index + 2]? = none)
    (branch : frame.block.term = .condBr test ⟨ready, []⟩ ⟨trap, []⟩)
    (destination : blocks[if value = 1 then ready else trap]? = some target) (noArgs : target.args = []) :
    ∃ after, Steps blocks returns frame 3 ⟨target, 0, after⟩ ∧ after.memory = frame.state.memory := by
  let loaded := assignSSA frame.state flag.name (.int w8 value)
  let good := truth (evalPred .eq w8 value 1)
  let tested := assignSSA loaded test.name (.int w1 good)
  let afterLoad := {frame with index := frame.index + 1, state := loaded}
  let afterCompare := {frame with index := frame.index + 2, state := tested}
  have evaluation := veir_load_backingCell frame.state ptr .i8 buffer idx alloc pointer allocated elem bound
  rw [cell] at evaluation
  have loadedStep : step blocks returns frame = .ok (.next afterLoad) := by
    apply step_at_instruction loadFlag
    simp [execInstruction, evaluation, loaded, assignSSA, Element.width, bind, Except.bind, pure, Except.pure]
  have readFlag : loaded.integer w8 flag = .ok value := integer_assigned _ _ _ _ flagTyped
  have readOne : loaded.integer w8 one = .ok 1 :=
    (integer_unaffected _ _ _ _ _ distinct).trans oneValue
  have testStep : step blocks returns afterLoad = .ok (.next afterCompare) := by
    apply step_at_instruction testFlag
    change execInstruction loaded (.bind test.name (.icmp .eq w8 flag one)) = .ok tested
    simp [execInstruction, evalOp, readFlag, readOne, tested, assignSSA, good, bind, Except.bind, pure, Except.pure]
  have readTest : tested.integer w1 test = .ok good := integer_assigned _ _ _ _ testTyped
  have branchStep := veir_condBr_selected blocks returns afterCompare test ⟨ready, []⟩ ⟨trap, []⟩ good
    endOfBody branch readTest
  have selected : (if (good != 0) = true then (⟨ready, []⟩ : Edge) else ⟨trap, []⟩) =
      ⟨if value = 1 then ready else trap, []⟩ := by
    by_cases h : value = 1 <;> simp [good, evalPred, truth, h]
  change _ = Except.map Step.next (transfer blocks tested _) at branchStep
  rw [selected, transfer_empty blocks tested _ _ destination noArgs] at branchStep
  exact ⟨tested, .next loadedStep (.next testStep (.next branchStep (.refl _))), rfl⟩

private theorem dispatch_pivot_not_resume (label : String) :
    (VeIR.Dispatch.pivotRef label).name ≠ "%resume" := by
  intro equal
  have h := congrArg (fun name : String => name.toList[2]?) equal
  simp [VeIR.Dispatch.pivotRef, VeIR.intRef, String.toList_append] at h

private theorem dispatch_test_not_resume (label : String) :
    (VeIR.Dispatch.testRef label).name ≠ "%resume" := by
  intro equal
  have h := congrArg (fun name : String => name.toList[2]?) equal
  simp [VeIR.Dispatch.testRef, VeIR.intRef, String.toList_append] at h

/-- Execute the exact continuation blocks used by `emitDispatch`. With the
    emitted blocks and destination in the block map, the selected continuation
    is reached without changing memory or evaluating the untaken CFG edge. -/
theorem veir_dispatch_steps (blocks : Blocks) (returns : Nat) (tree : VeIR.Dispatch)
    (label : String) (s : VeIRCore.State) (key : UInt64) (dest : VeIRCore.Block)
    (present : ∀ b ∈ tree.blocks label, blocks[b.label]? = some b)
    (resume : s.integer w64 (VeIR.intRef "%resume") = .ok key)
    (destination : blocks[tree.route key]? = some dest) (destArgs : dest.args = []) :
    ∃ fuel after, Steps blocks returns ⟨tree.entryBlock label, 0, s⟩ fuel ⟨dest, 0, after⟩ ∧
      after.memory = s.memory := by
  induction tree generalizing label s with
  | leaf target =>
    exact ⟨1, s, .next (step_br_empty rfl rfl destination destArgs) (.refl _), rfl⟩
  | split pivot left right ihLeft ihRight =>
    let pivotRef := VeIR.Dispatch.pivotRef label
    let testRef := VeIR.Dispatch.testRef label
    let condition := evalPred .ult w64 key pivot.toUInt64
    let afterConst := assignSSA s pivotRef.name (.int w64 pivot.toUInt64)
    let afterTest := assignSSA afterConst testRef.name (.int w1 (truth condition))
    let entry := (VeIR.Dispatch.split pivot left right).entryBlock label
    have firstStep : step blocks returns ⟨entry, 0, s⟩ = .ok (.next ⟨entry, 1, afterConst⟩) := by
      apply step_at_instruction rfl
      have canonical := veir_mask_small w64 pivot.toUInt64 (UInt64.toNat_lt _)
      change execInstruction s (.bind pivotRef.name (.const w64 pivot.toUInt64)) = .ok afterConst
      simp [execInstruction, evalOp, afterConst, assignSSA, canonical, bind, Except.bind, pure, Except.pure]
    have resumeAfterConst : afterConst.integer w64 (VeIR.intRef "%resume") = .ok key :=
      (integer_unaffected s _ _ _ _ (dispatch_pivot_not_resume label)).trans resume
    have readPivot : afterConst.integer w64 pivotRef = .ok pivot.toUInt64 :=
      integer_assigned s pivotRef w64 pivot.toUInt64 rfl
    have secondStep : step blocks returns ⟨entry, 1, afterConst⟩ = .ok (.next ⟨entry, 2, afterTest⟩) := by
      apply step_at_instruction rfl
      change execInstruction afterConst (.bind testRef.name (.icmp .ult w64 (VeIR.intRef "%resume") pivotRef)) =
        .ok afterTest
      simp [execInstruction, evalOp, resumeAfterConst, readPivot, bind, Except.bind, afterTest,
        assignSSA, condition, pure, Except.pure]
    have readTest : afterTest.integer w1 testRef = .ok (truth condition) :=
      integer_assigned afterConst testRef w1 (truth condition) rfl
    have resumeAfterTest : afterTest.integer w64 (VeIR.intRef "%resume") = .ok key :=
      (integer_unaffected afterConst _ _ _ _ (dispatch_test_not_resume label)).trans resumeAfterConst
    have branchStep := veir_condBr_selected blocks returns ⟨entry, 2, afterTest⟩ testRef
      ⟨VeIR.Dispatch.leftLabel label, []⟩ ⟨VeIR.Dispatch.rightLabel label, []⟩ _ rfl rfl readTest
    have presentLeft : ∀ b ∈ left.blocks (VeIR.Dispatch.leftLabel label), blocks[b.label]? = some b := by
      intro b mem
      apply present
      simp [VeIR.Dispatch.blocks, mem]
    have presentRight : ∀ b ∈ right.blocks (VeIR.Dispatch.rightLabel label), blocks[b.label]? = some b := by
      intro b mem
      apply present
      simp [VeIR.Dispatch.blocks, mem]
    cases decision : condition with
    | false =>
      let rightLabel := VeIR.Dispatch.rightLabel label
      have rightFound : blocks[rightLabel]? = some (right.entryBlock rightLabel) := by
        have labelEq : (right.entryBlock rightLabel).label = rightLabel := by cases right <;> rfl
        have found := presentRight (right.entryBlock rightLabel) (by rw [VeIR.Dispatch.blocks.eq_def]; exact List.mem_cons_self)
        simpa only [labelEq] using found
      have noArgs : (right.entryBlock rightLabel).args = [] := by cases right <;> rfl
      simp [decision, truth] at branchStep
      change _ = (transfer blocks afterTest ⟨rightLabel, []⟩).map Step.next at branchStep
      rw [transfer_empty _ _ _ _ rightFound noArgs] at branchStep
      have destRight : blocks[right.route key]? = some dest := by
        have outcome : evalPred .ult w64 key pivot.toUInt64 = false := decision
        simpa [VeIR.Dispatch.route, outcome] using destination
      obtain ⟨fuel, after, shorter, mem⟩ := ihRight rightLabel afterTest presentRight resumeAfterTest destRight
      exact ⟨fuel + 3, after, .next firstStep (.next secondStep (.next branchStep shorter)), mem⟩
    | true =>
      let leftLabel := VeIR.Dispatch.leftLabel label
      have leftFound : blocks[leftLabel]? = some (left.entryBlock leftLabel) := by
        have labelEq : (left.entryBlock leftLabel).label = leftLabel := by cases left <;> rfl
        have found := presentLeft (left.entryBlock leftLabel) (by rw [VeIR.Dispatch.blocks.eq_def]; exact List.mem_cons_self)
        simpa only [labelEq] using found
      have noArgs : (left.entryBlock leftLabel).args = [] := by cases left <;> rfl
      simp [decision, truth] at branchStep
      change _ = (transfer blocks afterTest ⟨leftLabel, []⟩).map Step.next at branchStep
      rw [transfer_empty _ _ _ _ leftFound noArgs] at branchStep
      have destLeft : blocks[left.route key]? = some dest := by
        have outcome : evalPred .ult w64 key pivot.toUInt64 = true := decision
        simpa [VeIR.Dispatch.route, outcome] using destination
      obtain ⟨fuel, after, shorter, mem⟩ := ihLeft leftLabel afterTest presentLeft resumeAfterTest destLeft
      exact ⟨fuel + 3, after, .next firstStep (.next secondStep (.next branchStep shorter)), mem⟩

/-- A valid resume index reaches its block using the actual emitted LLVM
    comparisons and branches. -/
theorem veir_dispatch_resume (blocks : Blocks) (returns : Nat) (resumes : Array String)
    (label : String) (s : VeIRCore.State) (key : UInt64) (target : String) (dest : VeIRCore.Block)
    (limit : resumes.size < 2^64)
    (present : ∀ b ∈ (VeIR.Dispatch.build resumes 0 resumes.size).blocks label, blocks[b.label]? = some b)
    (resume : s.integer w64 (VeIR.intRef "%resume") = .ok key)
    (index : resumes[key.toNat]? = some target)
    (found : blocks[target]? = some dest) (args : dest.args = []) :
    ∃ fuel after, Steps blocks returns
      ⟨(VeIR.Dispatch.build resumes 0 resumes.size).entryBlock label, 0, s⟩ fuel ⟨dest, 0, after⟩ ∧
       after.memory = s.memory := by
  have valid : key.toNat < resumes.size := by
    by_cases inside : key.toNat < resumes.size
    · exact inside
    · rw [Array.getElem?_eq_none (by omega)] at index
      contradiction
  have chosen := veir_dispatchTree_sound resumes 0 resumes.size key (Nat.zero_le _) valid (Nat.le_refl _) limit
  rw [index] at chosen
  exact veir_dispatch_steps blocks returns _ label s key dest present resume (by rw [chosen]; exact found) args

/-- The continuation emitter appends precisely the blocks used in the
    execution theorem. Neither allocation counter advances. -/
theorem veir_emitDispatch_blocks (s : VeIR.Output) (label : String) (tree : VeIR.Dispatch) :
    let blocks := s.blocks ++ tree.draftBlocks label
    (VeIR.emitDispatch label tree).run s =
      .ok ((), {s with blocks, point := blocks.size - 1, localValues := {}}) := by
  rfl

/-- An absent definition produces an error before the operation can proceed. -/
theorem llvm_undefined_ssa (s : VeIRCore.State) (r : Ref) (h : s.values[r.name]? = none) :
    s.lookup r = .error s!"LLVM UB: undefined SSA name {r.name}" := by
  simp [VeIRCore.State.lookup, h] <;> rfl

theorem llvm_undefined_block (blocks : Blocks) (s : VeIRCore.State) (dest : Edge)
    (h : blocks[dest.target]? = none) :
    transfer blocks s dest = .error s!"LLVM UB: undefined block {dest.target}" := by
  simp [transfer, h] <;> rfl

theorem llvm_allocation_oob (s : VeIRCore.State) (p : Pointer) (elem : Element) (a : Allocation)
    (allocated : allocation s p elem = .ok a)
    (outside : p.offset < 0 ∨ a.size ≤ p.offset.toNat) :
    checkedAccess s p elem = .error "LLVM UB: out-of-bounds allocation access" := by
  rcases outside with neg | endOfAlloc
  · simp [checkedAccess, allocated, bind, Except.bind, Int.not_le_of_gt neg] <;> rfl
  · simp [checkedAccess, allocated, bind, Except.bind, Nat.not_lt_of_le endOfAlloc] <;> rfl

theorem llvm_uninitialized_load (s : VeIRCore.State) (r : Ref) (elem : Element)
    (p : Pointer) (a : Allocation) (pointer : s.pointer r = .ok p)
    (inside : checkedAccess s p elem = .ok a) (unwritten : a.cells[p.offset.toNat]? = none) :
    evalOp s (.load elem r) = .error "LLVM UB: uninitialized allocation element" := by
  simp [evalOp, pointer, inside, unwritten, bind, Except.bind] <;> rfl

end Silmaril.Proofs.Machine.BNIL.VeIRSound
