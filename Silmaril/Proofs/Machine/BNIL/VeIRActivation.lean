module

public import Silmaril.Proofs.Machine.BNIL.VeIRExpr
import all Silmaril.Proofs.Machine.BNIL.VeIRSimulation
import all Silmaril.Proofs.Machine.BNIL.VeIRBuilder
import all Silmaril.Proofs.Machine.BNIL.VeIRCFG
import all Silmaril.Proofs.Machine.BNIL.VeIRMemory

public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

local instance : LawfulBEq Buffer where
  eq_of_beq := by
    intro a b h
    cases a <;> cases b <;> simp_all [BEq.beq, instBEqBuffer.beq]
  rfl := by
    intro a
    cases a <;> simp [BEq.beq, instBEqBuffer.beq]

/-- The slot-allocated part of the runtime state, with the flags separate
    from the defined backing words copied by a phi. -/
structure ActivationStorage (slots firstLocalSlot : Nat) (s : VeIRCore.State) : Prop where
  arena : ∃ (a : Allocation), s.memory[Buffer.arena]? = some a ∧ a.elem = .i64 ∧ a.size = slots ∧
    ∀ i, i < slots → a.cells[i]?.isSome
  flags : ∃ (a : Allocation), s.memory[Buffer.localInit]? = some a ∧ a.elem = .i8 ∧ a.size = slots
  wordPointer : ∀ i, i < slots → s.values[s!"%slot{i}"]? = some (.ptr ⟨.arena, i⟩)
  flagPointer : ∀ i, firstLocalSlot ≤ i → i < slots →
    s.values[s!"%slot_init{i}"]? = some (.ptr ⟨.localInit, i⟩)

structure ActivationMatches (base : Nat) (vars : Array (Option UInt64)) (s : VeIRCore.State) : Prop where
  flag : ∀ i, i < vars.size → backingCell s .localInit (base + i) =
    some (if vars[i]?.join.isSome then 1 else 0)
  word : ∀ i value, vars[i]? = some (some value) → backingCell s .arena (base + i) = some value

/-- A store to a slot changes exactly one backing cell, keeps the allocation
    shape and pointers, and preserves all buffers not used for slots. -/
structure ActivationStore (slots firstLocalSlot : Nat) (s next : VeIRCore.State)
    (buffer : Buffer) (slot : Nat) (word : UInt64) : Prop where
  storage : ActivationStorage slots firstLocalSlot next
  ssa : next.values = s.values
  allocations : ∀ b, b ≠ buffer → next.memory[b]? = s.memory[b]?
  cells : ∀ (b : Buffer) (i : Nat), backingCell next b i =
    if b = buffer ∧ i = slot then some word else backingCell s b i

private theorem slotValue {s : VeIRCore.State} {ref : Ref} {ptr : Pointer}
    (typed : ref.ty = .ptr) (read : s.values[ref.name]? = some (.ptr ptr)) : s.pointer ref = .ok ptr := by
  simp [VeIRCore.State.pointer, VeIRCore.State.lookup, read, typed, Value.ty, bind, Except.bind, pure, Except.pure]

private theorem store_at_slot {s : VeIRCore.State} {slots first : Nat}
    (store : ActivationStorage slots first s) (buffer : Buffer) (elem : Element)
    (addr val : Ref) (slot : Nat) (word : UInt64)
    (access : (buffer = .arena ∧ elem = .i64) ∨ (buffer = .localInit ∧ elem = .i8))
    (ptr : s.pointer addr = .ok ⟨buffer, slot⟩) (bound : slot < slots)
    (value : s.integer elem.width val = .ok word) :
    ∃ next, execInstruction s (.store elem val addr) = .ok next ∧
      ActivationStore slots first s next buffer slot word := by
  obtain ⟨a, aFound, aTy, aSize, aDef⟩ := store.arena
  obtain ⟨flags, flagFound, flagTy, flagSize⟩ := store.flags
  have spec : ∃ a, s.memory[buffer]? = some a ∧ a.elem = elem ∧ a.size = slots := by
    rcases access with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨a, aFound, aTy, aSize⟩
    · exact ⟨flags, flagFound, flagTy, flagSize⟩
  obtain ⟨old, found, ty, size⟩ := spec
  let updated := {old with cells := old.cells.insert slot word}
  let next := {s with memory := s.memory.insert buffer updated}
  have ran : execInstruction s (.store elem val addr) = .ok next := by
    simp [execInstruction, value, ptr, checkedAccess, allocation, found, ty, size, bound,
      next, updated, bind, Except.bind, pure, Except.pure]
  have reads : ∀ b, b ≠ buffer → next.memory[b]? = s.memory[b]? := by
    intro b diff
    simp [next, Std.HashMap.getElem?_insert, Ne.symm diff]
  have inserted : next.memory[buffer]? = some updated := by simp [next]
  obtain ⟨out, executed, _, precise⟩ :=
    veir_store_backingCell s addr val elem buffer slot old word value ptr found ty (by rwa [size])
  have equal : out = next := Except.ok.inj (executed.symm.trans ran)
  subst out
  refine ⟨next, ran, ⟨?_, rfl, reads, precise⟩⟩
  constructor
  · by_cases same : buffer = .arena
    · subst buffer
      refine ⟨updated, inserted, ?_, size, ?_⟩
      · rcases access with ⟨_, rfl⟩ | ⟨impossible, _⟩
        · exact ty
        · cases impossible
      · have oldEq := Option.some.inj (found.symm.trans aFound)
        intro i hi
        simp [updated, Std.HashMap.getElem?_insert, oldEq, aDef i hi, apply_ite]
    · exact ⟨a, (reads _ (Ne.symm same)).trans aFound, aTy, aSize, aDef⟩
  · by_cases same : buffer = .localInit
    · subst buffer
      refine ⟨updated, inserted, ?_, size⟩
      rcases access with ⟨impossible, _⟩ | ⟨_, rfl⟩
      · cases impossible
      · exact ty
    · exact ⟨flags, (reads _ (Ne.symm same)).trans flagFound, flagTy, flagSize⟩
  · exact store.wordPointer
  · exact store.flagPointer

/-- The exact word-slot store emitted by local assignment or parameter entry. -/
theorem veir_store_slot (s : VeIRCore.State) (slots first slot : Nat) (val : Ref) (word : UInt64)
    (storage : ActivationStorage slots first s) (bound : slot < slots)
    (value : s.integer w64 val = .ok word) :
    ∃ next,
      execInstruction s (.store .i64 val (VeIR.ptrRef s!"%slot{slot}")) = .ok next ∧
      ActivationStore slots first s next .arena slot word :=
  store_at_slot storage .arena .i64 _ _ _ _ (.inl ⟨rfl, rfl⟩)
    (slotValue rfl (storage.wordPointer _ bound)) bound value

/-- The exact flag-slot store emitted by local assignment, entry, and phi. -/
theorem veir_store_init (s : VeIRCore.State) (slots first slot : Nat) (val : Ref) (word : UInt64)
    (storage : ActivationStorage slots first s) (lo : first ≤ slot) (hi : slot < slots)
    (value : s.integer w8 val = .ok word) :
    ∃ next,
      execInstruction s (.store .i8 val (VeIR.ptrRef s!"%slot_init{slot}")) = .ok next ∧
      ActivationStore slots first s next .localInit slot word :=
  store_at_slot storage .localInit .i8 _ _ _ _ (.inr ⟨rfl, rfl⟩)
    (slotValue rfl (storage.flagPointer _ lo hi)) hi value

private def slotRef (slot : Nat) : Ref := VeIR.ptrRef s!"%slot{slot}"

private def initRef (slot : Nat) : Ref := VeIR.ptrRef s!"%slot_init{slot}"

private def clearCode (zero : Ref) (slot : Nat) : Instruction := .store .i8 zero (initRef slot)

private structure ParamWrite where
  slot : Nat
  value : Ref
  one : Ref

private def ParamWrite.code (param : ParamWrite) : List Instruction :=
  [.store .i64 param.value (slotRef param.slot), .store .i8 param.one (initRef param.slot)]

private def ParamWrite.input (param : ParamWrite) : Nat × Ref := (param.slot, param.value)

private def FlagDeclared (s : VeIR.Output) (r : Ref) (value : UInt64) : Prop :=
  r.ty = .int w8 ∧ Instruction.bind r.name (.const w8 value) ∈ s.constantDecls.toList

private structure InlineEmission (s t : VeIR.Output) (ops : List Instruction) : Prop where
  block : ∀ b, s.blocks[s.point]? = some b →
    t.blocks[t.point]? = some {b with body := b.body ++ ops.toArray}
  firstLocalSlot : t.firstLocalSlot = s.firstLocalSlot
  constants : s.constantDecls.toList <+: t.constantDecls.toList
  declared : ConstantsDeclared s → ConstantsDeclared t

private theorem InlineEmission.refl (s : VeIR.Output) : InlineEmission s s [] := by
  exact ⟨fun _ h => by simpa using h, rfl, ⟨[], by simp⟩, id⟩

private theorem InlineEmission.trans {r s t : VeIR.Output} {ops more : List Instruction}
    (prefixRun : InlineEmission r s ops) (suffixRun : InlineEmission s t more) :
    InlineEmission r t (ops ++ more) := by
  refine ⟨?_, suffixRun.firstLocalSlot.trans prefixRun.firstLocalSlot,
    prefixRun.constants.trans suffixRun.constants, suffixRun.declared ∘ prefixRun.declared⟩
  intro b found
  simpa [Array.append_assoc] using suffixRun.block _ (prefixRun.block _ found)

private theorem appendInstruction (s t : VeIR.Output) (i : Instruction)
    (run : (VeIR.addInstruction i).run s = .ok ((), t)) : InlineEmission s t [i] := by
  cases Except.ok.inj run
  refine ⟨?_, rfl, ⟨[], by simp⟩, fun h => h⟩
  intro b found
  simp [Array.getElem?_modify, found]

private theorem appendFlagConstant (s t : VeIR.Output) (r : Ref) (n : UInt64)
    (small : n.toNat < 2 ^ 8) (decl : ConstantsDeclared s)
    (run : (VeIR.constant n 8).run s = .ok (r, t)) :
    InlineEmission s t [] ∧ FlagDeclared t r n := by
  have ⟨nextDeclared, indexed⟩ := veir_constant_declared _ _ _ _ _ decl run
  have ⟨w, bits, typed, found⟩ := nextDeclared _ _ _ indexed
  have eq : w = w8 := by cases w; cases bits; rfl
  subst w
  have maskId := veir_mask_small w8 n small
  change mask 8 n = n at maskId
  rw [maskId] at found
  refine ⟨?_, typed, found⟩
  unfold VeIR.constant at run
  rw [StateT.run_bind, StateT.run_get] at run
  simp only [bind, Except.bind, pure, Except.pure] at run
  cases h : s.constants[(8, n)]? with
  | some ref =>
    rw [h] at run
    cases Except.ok.inj run
    exact .refl s
  | none =>
    rw [h] at run
    have checked : Width.checked 8 = .ok w8 := rfl
    rw [checked] at run
    cases Except.ok.inj run
    exact ⟨fun _ h => by simpa using h, rfl, ⟨[.bind ("%" ++ s!"k{s.nextName}") (.const w8 (mask 8 n))], by simp⟩,
      fun _ => nextDeclared⟩

private theorem flag_declared_mono {s t : VeIR.Output} {r : Ref} {v : UInt64}
    (prefixDecl : s.constantDecls.toList <+: t.constantDecls.toList)
    (known : FlagDeclared s r v) : FlagDeclared t r v :=
  ⟨known.1, prefixDecl.subset known.2⟩

private theorem clear_loop (items : List Nat) (zero : Ref) (s t : VeIR.Output)
    (run : (items.foldlM (fun (_ : PUnit) slot => VeIR.store zero (initRef slot) .i8) PUnit.unit).run s =
      .ok (PUnit.unit, t)) :
    InlineEmission s t (items.map (clearCode zero)) := by
  induction items generalizing s with
  | nil => cases Except.ok.inj run; exact InlineEmission.refl _
  | cons slot rest ih =>
    rw [List.foldlM_cons, StateT.run_bind] at run
    obtain ⟨⟨⟨⟩, mid⟩, emitted, tail⟩ := veir_except_bind_ok run
    exact (appendInstruction s mid (clearCode zero slot) emitted).trans (ih mid tail)

private theorem appendWriteLocal (s t : VeIR.Output) (slot : Nat) (val : Ref)
    (localSlot : s.firstLocalSlot ≤ slot) (decl : ConstantsDeclared s)
    (run : (VeIR.writeLocal slot val).run s = .ok ((), t)) :
    ∃ param : ParamWrite, param.input = (slot, val) ∧ FlagDeclared t param.one 1 ∧
      InlineEmission s t param.code := by
  unfold VeIR.writeLocal at run
  rw [StateT.run_bind] at run
  obtain ⟨⟨_, wordBuilder⟩, wroteWord, rest⟩ := veir_except_bind_ok run
  have wordExt := appendInstruction s wordBuilder (.store .i64 val (slotRef slot)) wroteWord
  rw [StateT.run_bind, StateT.run_get, pure_bind] at rest
  have localHere : wordBuilder.firstLocalSlot ≤ slot := by rwa [wordExt.firstLocalSlot]
  simp only [ge_iff_le, localHere, ite_true] at rest
  rw [StateT.run_bind] at rest
  obtain ⟨⟨one, withOne⟩, oneRun, remaining⟩ := veir_except_bind_ok rest
  obtain ⟨oneExt, live⟩ := appendFlagConstant _ _ _ _ (by decide) (wordExt.declared decl) oneRun
  rw [StateT.run_bind] at remaining
  obtain ⟨⟨_, flagBuilder⟩, wroteFlag, updatedCache⟩ := veir_except_bind_ok remaining
  have flagExt := appendInstruction withOne flagBuilder (.store .i8 one (initRef slot)) wroteFlag
  cases Except.ok.inj updatedCache
  refine ⟨⟨slot, val, one⟩, rfl, flag_declared_mono flagExt.constants live, ?_⟩
  have cacheExt : InlineEmission flagBuilder {flagBuilder with
      localValues := flagBuilder.localValues.insert slot val} [] :=
    ⟨fun _ h => by simpa using h, rfl, ⟨[], by simp⟩, id⟩
  simpa [ParamWrite.code] using (wordExt.trans oneExt).trans (flagExt.trans cacheExt)

private theorem param_loop (items : List (Nat × Ref)) (s t : VeIR.Output)
    (valid : ∀ pair ∈ items, s.firstLocalSlot ≤ pair.1) (decl : ConstantsDeclared s)
    (run : (items.foldlM (fun (_ : PUnit) pair => VeIR.writeLocal pair.1 pair.2) PUnit.unit).run s =
      .ok (PUnit.unit, t)) :
    ∃ writes : List ParamWrite, writes.map ParamWrite.input = items ∧
      (∀ w ∈ writes, FlagDeclared t w.one 1) ∧
      InlineEmission s t (writes.flatMap ParamWrite.code) := by
  induction items generalizing s with
  | nil =>
    cases Except.ok.inj run
    exact ⟨[], rfl, (by simp), InlineEmission.refl _⟩
  | cons pair items ih =>
    rcases pair with ⟨slot, value⟩
    rw [List.foldlM_cons, StateT.run_bind] at run
    obtain ⟨⟨⟨⟩, mid⟩, ran, remaining⟩ := veir_except_bind_ok run
    obtain ⟨param, inputEq, one, emission⟩ :=
      appendWriteLocal s mid slot value (valid _ List.mem_cons_self) decl ran
    have validMid : ∀ pair ∈ items, mid.firstLocalSlot ≤ pair.1 := by
      intro pair mem
      rw [emission.firstLocalSlot]
      exact valid pair (List.mem_cons_of_mem _ mem)
    obtain ⟨writes, inputs, flags, tail⟩ := ih mid validMid (emission.declared decl) remaining
    refine ⟨param :: writes, by simp [inputEq, inputs], ?_, emission.trans tail⟩
    intro w mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact flag_declared_mono tail.constants one
    · exact flags w later

private theorem enter_emission (entry : VeIR.Instance) (args : List Ref) (s t : VeIR.Output)
    (before : VeIR.DraftBlock) (current : s.blocks[s.point]? = some before)
    (slots : ∀ slot ∈ entry.params, s.firstLocalSlot ≤ slot) (decl : ConstantsDeclared s)
    (built : (VeIR.enter entry args).run s = .ok ((), t)) :
    ∃ zero : Ref, ∃ params : List ParamWrite,
      params.map ParamWrite.input = entry.params.zip args ∧ FlagDeclared t zero 0 ∧
      (∀ w ∈ params, FlagDeclared t w.one 1) ∧
      t.blocks[t.point]? = some {before with
        body := before.body ++
          (((List.range' entry.base entry.locals).map (clearCode zero)) ++
            params.flatMap ParamWrite.code).toArray
        term := some (.br ⟨entry.entryBlock, []⟩)} := by
  unfold VeIR.enter at built
  by_cases arity : args.length = entry.params.length
  · simp only [arity, beq_self_eq_true, ite_true] at built
    rw [StateT.run_bind] at built
    obtain ⟨⟨zero, withZero⟩, zeroRun, rest⟩ := veir_except_bind_ok built
    obtain ⟨zeroExt, zeroDeclared⟩ := appendFlagConstant s withZero zero 0 (by decide) decl zeroRun
    rw [Std.Legacy.Range.forIn_eq_forIn_range', StateT.run_bind] at rest
    obtain ⟨⟨⟨⟩, cleared⟩, clearRun, more⟩ := veir_except_bind_ok rest
    have clearExt := clear_loop (List.range' entry.base entry.locals) zero withZero cleared
      (by simpa [Std.Legacy.Range.size, initRef] using clearRun)
    have clearedExt := zeroExt.trans clearExt
    rw [StateT.run_bind] at more
    obtain ⟨⟨⟨⟩, withParams⟩, paramsRun, branchRun⟩ := veir_except_bind_ok more
    have valid : ∀ pair ∈ entry.params.zip args, cleared.firstLocalSlot ≤ pair.1 := by
      intro pair mem
      rw [clearedExt.firstLocalSlot]
      exact slots pair.1 (List.of_mem_zip (by exact mem)).1
    obtain ⟨params, inputs, flags, paramExt⟩ :=
      param_loop _ _ _ valid (clearedExt.declared decl) (by simpa using paramsRun)
    have grows := clearedExt.trans paramExt
    have currentParams := grows.block _ current
    cases Except.ok.inj branchRun
    refine ⟨zero, params, inputs, flag_declared_mono (clearExt.constants.trans paramExt.constants) zeroDeclared,
      flags, ?_⟩
    simp [Array.getElem?_modify, currentParams]
  · simp [arity, StateT.run_bind] at built
    change Except.error "wrong argument count" = _ at built
    cases built

private theorem flagLive {s setup : VeIR.Output} {target : VeIRCore.State} {r : Ref} {v : UInt64}
    (includes : s.constantDecls.toList <+: setup.constantDecls.toList)
    (live : ConstantsLive setup target) (literal : FlagDeclared s r v) (small : v.toNat < 2 ^ 8) :
    target.integer w8 r = .ok v := by
  have value := live r.name w8 v (includes.subset literal.2)
  rw [veir_mask_small w8 v small] at value
  have eq : r = ⟨r.name, .int w8⟩ := by cases r; cases literal.1; rfl
  exact eq.symm ▸ value

private def execBody (s : VeIRCore.State) (ops : List Instruction) : Except String VeIRCore.State :=
  ops.foldlM execInstruction s

private theorem execBody_append (s : VeIRCore.State) (a b : List Instruction) :
    execBody s (a ++ b) = (execBody s a >>= (execBody · b)) :=
  List.foldlM_append

private theorem index_preserved {s t : VeIRCore.State} (h : s.values = t.values) (w : Width) (r : Ref) :
    s.integer w r = t.integer w r := by
  simp only [VeIRCore.State.integer, VeIRCore.State.lookup, h]

private theorem executeClear (slots first : Nat) (indices : List Nat) (zero : Ref) (s : VeIRCore.State)
    (storage : ActivationStorage slots first s) (readsZero : s.integer w8 zero = .ok 0)
    (localIndices : ∀ i ∈ indices, first ≤ i ∧ i < slots) :
    ∃ t, execBody s (indices.map (clearCode zero)) = .ok t ∧
      ActivationStorage slots first t ∧ t.values = s.values ∧
      (∀ (b : Buffer), b ≠ .localInit → t.memory[b]? = s.memory[b]?) ∧
      ∀ (b : Buffer) (i : Nat), backingCell t b i =
        if b = .localInit ∧ i ∈ indices then some 0 else backingCell s b i := by
  induction indices generalizing s with
  | nil => exact ⟨s, rfl, storage, rfl, fun _ _ => rfl, fun _ _ => by simp⟩
  | cons slot rest ih =>
    obtain ⟨lo, hi⟩ := localIndices slot List.mem_cons_self
    obtain ⟨mid, wrote, updates⟩ := veir_store_init s slots first slot zero 0 storage lo hi readsZero
    have midZero := (index_preserved updates.ssa w8 zero).trans readsZero
    obtain ⟨t, continued, after, sameSsa, sameAlloc, cells⟩ := ih mid updates.storage midZero
      (fun i mem => localIndices i (List.mem_cons_of_mem _ mem))
    refine ⟨t, ?_, after, sameSsa.trans updates.ssa, ?_, ?_⟩
    · change execInstruction s (clearCode zero slot) >>= (execBody · (rest.map (clearCode zero))) = _
      change execInstruction s (clearCode zero slot) = .ok mid at wrote
      rw [wrote]
      exact continued
    · exact fun b other => (sameAlloc b other).trans (updates.allocations b other)
    · intro b i
      rw [cells, updates.cells]
      by_cases buf : b = .localInit <;> by_cases eq : i = slot <;> by_cases later : i ∈ rest <;>
        simp [buf, eq, later]

private theorem slotSetOptional (s mid t : VeIRCore.State) (slots first base i : Nat)
    (vars : Array (Option UInt64)) (word : UInt64) (opt : Option UInt64) (within : i < vars.size)
    (matchesVars : ActivationMatches base vars s) (wordMatches : ∀ v, opt = some v → word = v)
    (wrote : ActivationStore slots first s mid .arena (base + i) word)
    (marked : ActivationStore slots first mid t .localInit (base + i) (truth opt.isSome)) :
    ActivationMatches base (vars.set! i opt) t := by
  constructor
  · intro j bound
    rw [marked.cells, wrote.cells, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    by_cases same : i = j
    · subst j; simp [within, truth]
    · have jBound : j < vars.size := by simpa using bound
      simp [same, Ne.symm same, matchesVars.flag j jBound]
  · intro j value found
    rw [marked.cells, wrote.cells]
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at found
    by_cases same : i = j
    · subst j
      have eq : opt = some value := by simpa [within] using found
      simp [wordMatches value eq]
    · simp only [same, ite_false] at found
      simp [Ne.symm same, matchesVars.word j value found]

private theorem slotSet (s mid t : VeIRCore.State) (slots first base i : Nat) (vars : Array (Option UInt64))
    (word : UInt64) (within : i < vars.size) (matchesVars : ActivationMatches base vars s)
    (wrote : ActivationStore slots first s mid .arena (base + i) word)
    (marked : ActivationStore slots first mid t .localInit (base + i) 1) :
    ActivationMatches base (vars.set! i (some word)) t :=
  slotSetOptional s mid t slots first base i vars word (some word) within matchesVars
    (fun _ eq => Option.some.inj eq) wrote marked

private theorem executeParams (slots first base count : Nat) (writes : List ParamWrite)
    (getWord : Ref → UInt64) (s : VeIRCore.State) (vars : Array (Option UInt64))
    (storage : ActivationStorage slots first s) (withinArena : base + count ≤ slots) (isLocal : first ≤ base)
    (lengthEq : vars.size = count) (matchesVars : ActivationMatches base vars s)
    (bounded : ∀ param ∈ writes, base ≤ param.slot ∧ param.slot < base + count)
    (readArgs : ∀ param ∈ writes, s.integer w64 param.value = .ok (getWord param.value))
    (readFlags : ∀ param ∈ writes, s.integer w8 param.one = .ok 1) :
    ∃ t, execBody s (writes.flatMap ParamWrite.code) = .ok t ∧ t.values = s.values ∧
      ActivationStorage slots first t ∧
      ActivationMatches base
        (writes.foldl (fun a param => a.set! (param.slot - base) (some (getWord param.value))) vars) t ∧
      (∀ (b : Buffer), b ≠ .arena → b ≠ .localInit → t.memory[b]? = s.memory[b]?) ∧
      ∀ (b : Buffer) (i : Nat), i < base ∨ base + count ≤ i → backingCell t b i = backingCell s b i := by
  induction writes generalizing s vars with
  | nil => exact ⟨s, rfl, rfl, storage, matchesVars, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | cons w rest ih =>
    obtain ⟨lo, hi⟩ := bounded w List.mem_cons_self
    obtain ⟨mid, wrote, writable⟩ := veir_store_slot s slots first w.slot w.value (getWord w.value) storage
      (by omega) (readArgs w List.mem_cons_self)
    obtain ⟨marked, writeFlag, markedWrite⟩ := veir_store_init mid slots first w.slot w.one 1 writable.storage
      (by omega) (by omega) ((index_preserved writable.ssa w8 w.one).trans (readFlags w List.mem_cons_self))
    let vars' := vars.set! (w.slot - base) (some (getWord w.value))
    have matchAfter : ActivationMatches base vars' marked := by
      have pos : base + (w.slot - base) = w.slot := by omega
      exact slotSet s mid marked slots first base (w.slot - base) vars _ (by omega) matchesVars
        (by rwa [pos]) (by rwa [pos])
    have unchanged := markedWrite.ssa.trans writable.ssa
    obtain ⟨t, finished, ssa, alloc, matched, foreign, frame⟩ :=
      ih marked vars' markedWrite.storage (by simpa [vars'] using lengthEq) matchAfter
        (fun p mem => bounded p (List.mem_cons_of_mem _ mem))
        (fun p mem => (index_preserved unchanged w64 p.value).trans (readArgs p (List.mem_cons_of_mem _ mem)))
        (fun p mem => (index_preserved unchanged w8 p.one).trans (readFlags p (List.mem_cons_of_mem _ mem)))
    refine ⟨t, ?_, ssa.trans unchanged, alloc, matched, ?_, ?_⟩
    · change (execInstruction s (.store .i64 w.value (slotRef w.slot)) >>= fun afterWord =>
          execInstruction afterWord (.store .i8 w.one (initRef w.slot)) >>=
            (execBody · (rest.flatMap ParamWrite.code))) = _
      change execInstruction s (.store .i64 w.value (slotRef w.slot)) = .ok mid at wrote
      change execInstruction mid (.store .i8 w.one (initRef w.slot)) = .ok marked at writeFlag
      rw [wrote]
      change (execInstruction mid (.store .i8 w.one (initRef w.slot)) >>=
        (execBody · (rest.flatMap ParamWrite.code))) = _
      rw [writeFlag]
      exact finished
    · intro b notArena notInit
      exact (foreign b notArena notInit).trans
        ((markedWrite.allocations b notInit).trans (writable.allocations b notArena))
    · intro b i outside
      rw [frame b i outside, markedWrite.cells, writable.cells]
      have idx : i ≠ w.slot := by omega
      simp [idx]

private theorem execBody_steps (blocks : Blocks) (returns : Nat) (start : VeIRCore.Frame)
    (ops : List Instruction) (out : VeIRCore.State)
    (suffix : ∀ j instr, ops[j]? = some instr → start.block.body[start.index + j]? = some instr)
    (executed : execBody start.state ops = .ok out) :
    Steps blocks returns start ops.length {start with index := start.index + ops.length, state := out} := by
  induction ops generalizing start with
  | nil =>
    cases Except.ok.inj executed
    simpa using Steps.refl (blocks := blocks) (returns := returns) start
  | cons instr ops ih =>
    have head : start.block.body[start.index]? = some instr := by simpa using suffix 0 instr rfl
    change (execInstruction start.state instr >>= (execBody · ops)) = _ at executed
    obtain ⟨mid, first, rest⟩ := veir_except_bind_ok executed
    let next := {start with index := start.index + 1, state := mid}
    have atTail : ∀ j instr, ops[j]? = some instr → next.block.body[next.index + j]? = some instr := by
      intro j instr present
      have h := suffix (j + 1) instr present
      simpa [next, Nat.add_assoc, Nat.add_comm 1 j] using h
    have composed := Steps.next (step_at_instruction head first) (ih next atTail rest)
    simpa [next, Nat.add_assoc, Nat.add_comm 1 ops.length] using composed

private def argumentWord (s : VeIRCore.State) (r : Ref) : UInt64 :=
  (s.integer w64 r).toOption.getD 0

private theorem argumentWords (s : VeIRCore.State) (args : List Ref) (words : List UInt64)
    (run : args.mapM (s.integer w64) = .ok words) :
    args.map (argumentWord s) = words ∧ ∀ arg ∈ args, s.integer w64 arg = .ok (argumentWord s arg) := by
  induction args generalizing words with
  | nil => cases Except.ok.inj run; exact ⟨rfl, by simp⟩
  | cons arg args ih =>
    rw [List.mapM_cons] at run
    obtain ⟨word, read, rest⟩ := veir_except_bind_ok run
    obtain ⟨vals, tail, done⟩ := veir_except_bind_ok rest
    cases Except.ok.inj done
    have getWord : argumentWord s arg = word := by simp [argumentWord, read, Except.toOption]
    obtain ⟨listEq, live⟩ := ih vals tail
    exact ⟨by simp [getWord, listEq], by simpa [List.mem_cons, getWord, read] using live⟩

/-- Source initial variables for an activation whose compiled parameter slots
    are numbered from `base`. -/
@[expose] def enteredVars (entry : VeIR.Instance) (words : List UInt64) : Array (Option UInt64) :=
  ((entry.params.map (· - entry.base)).zip words).foldl (fun a (i, word) => a.set! i (some word))
    (Array.replicate entry.locals none)

private theorem matches_to_locals {base : Nat} {vars : Array (Option UInt64)} {s : VeIRCore.State}
    (matching : ActivationMatches base vars s) : LocalsMatch s base vars := by
  intro i val read
  have bound : i < vars.size := (Array.getElem?_eq_some_iff.mp read).1
  exact ⟨by simpa [read, truth] using matching.flag i bound,
    fun value eq => matching.word i value (eq ▸ read)⟩

private theorem activationStorage_fixed {setup : VeIR.Output} {layout : MemoryLayout}
    {slots first capacity : Nat} {s : VeIRCore.State} (fixed : ActivationFixed setup layout slots first capacity s) :
    ActivationStorage slots first s :=
  ⟨fixed.arena, fixed.localInit, fixed.slotPtrs, fixed.initPtrs⟩

private theorem restore_fixed {setup : VeIR.Output} {layout : MemoryLayout} {slots first capacity : Nat}
    {s t : VeIRCore.State} (fixed : ActivationFixed setup layout slots first capacity s)
    (allocated : ActivationStorage slots first t) (ssa : t.values = s.values)
    (foreign : ∀ (b : Buffer), b ≠ .arena → b ≠ .localInit → t.memory[b]? = s.memory[b]?) :
    ActivationFixed setup layout slots first capacity t := by
  refine ⟨?_, ssa ▸ fixed.arenaBase, allocated.arena, allocated.wordPointer, ssa ▸ fixed.initBase,
    allocated.flags, allocated.flagPointer, ssa ▸ fixed.traceBase, ?_, ssa ▸ fixed.byteInitBase, ?_, ?_⟩
  · intro name width word declared
    exact (index_preserved ssa width _).trans (fixed.constants name width word declared)
  · rw [foreign .trace (by decide) (by decide)]
    exact fixed.trace
  · rw [foreign .byteInit (by decide) (by decide)]
    exact fixed.byteInit
  · intro i r h
    rw [ssa, foreign (.region i) (by intro h; cases h) (by intro h; cases h)]
    exact fixed.regions i r h

/-- Execute the flag reset, parameter stores, and branch actually emitted by
    `VeIR.enter`. The successor matches the source entry locals, even for a
    reused activation. All SSA bindings and cells outside the slice survive. -/
theorem veir_enter_steps {setup body : VeIR.Output} {mod : VeIRModule} {blocks : Blocks}
    (assembly : BodyAssembly setup body mod blocks) (start : VeIRCore.Frame)
    (s t : VeIR.Output) (entry : VeIR.Instance) (args : List Ref) (words : List UInt64)
    (layout : MemoryLayout) (slots first capacity : Nat)
    (point : AtPoint blocks s start) (extension : OutputExtends t body)
    (built : (VeIR.enter entry args).run s = .ok ((), t))
    (pool : ConstantsDeclared s) (constantPrefix : t.constantDecls.toList <+: setup.constantDecls.toList)
    (firstInBuilder : s.firstLocalSlot = first)
    (fixed : ActivationFixed setup layout slots first capacity start.state)
    (isLocal : first ≤ entry.base) (fits : entry.base + entry.locals ≤ slots)
    (params : ∀ i ∈ entry.params, entry.base ≤ i ∧ i < entry.base + entry.locals)
    (argsRead : args.mapM (start.state.integer w64) = .ok words)
    (dest : VeIRCore.Block) (resolved : blocks[entry.entryBlock]? = some dest) (noArgs : dest.args = []) :
    ∃ fuel out, Steps blocks mod.returnCount start fuel ⟨dest, 0, out⟩ ∧
      LocalsMatch out entry.base (enteredVars entry words) ∧
      ActivationFixed setup layout slots first capacity out ∧ out.values = start.state.values ∧
      (∀ (b : Buffer), b ≠ .arena → b ≠ .localInit → out.memory[b]? = start.state.memory[b]?) ∧
      ∀ (b : Buffer) (i : Nat), i < entry.base ∨ entry.base + entry.locals ≤ i →
        backingCell out b i = backingCell start.state b i := by
  obtain ⟨before, found, mapped, ix⟩ := point
  obtain ⟨zero, writes, inputs, zeroDecl, oneDecl, emitted⟩ :=
    enter_emission entry args s t before found (fun i mem => by have h := params i mem; omega) pool built
  let clear := List.range' entry.base entry.locals
  let ops := clear.map (clearCode zero) ++ writes.flatMap ParamWrite.code
  obtain ⟨closed, sameLabel, _, _, closedBlock⟩ := veir_finish_body_prefix t setup body mod mod.returnCount
    t.point _ blocks assembly.header extension emitted assembly.assembly assembly.blockMap
  have same : closed = start.block := Option.some.inj (sameLabel.symm.trans mapped)
  have blockEq : start.block = ⟨before.label, before.args, before.body ++ ops.toArray,
      .br ⟨entry.entryBlock, []⟩⟩ := same.symm.trans (closedBlock _ rfl)
  have allCleared : ∀ i ∈ clear, first ≤ i ∧ i < slots := by
    intro i found
    obtain ⟨j, hj, loc⟩ := List.mem_range'.mp found
    simp at loc
    omega
  have zeroRead := flagLive constantPrefix fixed.constants zeroDecl (by decide)
  obtain ⟨cleared, reset, storage, noNewSsa, foreignReset, cells⟩ :=
    executeClear slots first clear zero start.state (activationStorage_fixed fixed) zeroRead allCleared
  let freshVars := Array.replicate entry.locals (none : Option UInt64)
  have matchClear : ActivationMatches entry.base freshVars cleared := by
    constructor
    · intro i bound
      have hi : i < entry.locals := by simpa [freshVars] using bound
      have member : entry.base + i ∈ clear := List.mem_range'.mpr ⟨i, hi, by simp⟩
      rw [cells]
      simp [member, freshVars, hi]
    · intro i word impossible
      simp only [freshVars, Array.getElem?_replicate] at impossible
      split at impossible <;> cases impossible
  obtain ⟨ints, allArgs⟩ := argumentWords start.state args words argsRead
  have inputMembership (w : ParamWrite) (mem : w ∈ writes) : w.input ∈ entry.params.zip args := by
    rw [← inputs]
    exact List.mem_map_of_mem mem
  have bounded : ∀ w ∈ writes, entry.base ≤ w.slot ∧ w.slot < entry.base + entry.locals := by
    intro w mem
    exact params _ (List.of_mem_zip (inputMembership w mem)).1
  obtain ⟨out, written, stillSsa, allocated, matchFinal, foreignWritten, cellsWritten⟩ :=
    executeParams slots first entry.base entry.locals writes (argumentWord start.state) cleared freshVars storage
      fits isLocal (by simp [freshVars]) matchClear bounded
      (fun w mem => (index_preserved noNewSsa _ _).trans (allArgs _ (List.of_mem_zip (inputMembership w mem)).2))
      (fun w mem => (index_preserved noNewSsa _ _).trans (flagLive constantPrefix fixed.constants (oneDecl w mem) (by decide)))
  have runtimeSsa := stillSsa.trans noNewSsa
  have foreign : ∀ (b : Buffer), b ≠ .arena → b ≠ .localInit → out.memory[b]? = start.state.memory[b]? :=
    fun b ha hi => (foreignWritten b ha hi).trans (foreignReset b hi)
  have starts : ∀ j, start.block.body[start.index + j]? = ops[j]? := by
    intro j
    rw [blockEq, ix, Array.getElem?_append_right (Nat.le_add_right _ _)]
    simp
  have execs : execBody start.state ops = .ok out := by
    rw [show ops = _ ++ _ from rfl, execBody_append, reset]
    exact written
  have prefixSteps := execBody_steps blocks mod.returnCount start ops out (fun j _ h => (starts j).trans h) execs
  let last := {start with index := start.index + ops.length, state := out}
  have branch : step blocks mod.returnCount last = .ok (.next ⟨dest, 0, out⟩) := by
    apply step_br_empty (by simpa [last] using starts ops.length) _ resolved noArgs
    simp [last, blockEq]
  refine ⟨ops.length + 1, out, ?_, ?_, restore_fixed fixed allocated runtimeSsa foreign, runtimeSsa, foreign, ?_⟩
  · exact prefixSteps.trans (.next branch (.refl _))
  · have wordsFromWrites :
        writes.map (fun w => (w.slot - entry.base, argumentWord start.state w.value)) =
          (entry.params.map (· - entry.base)).zip words := by
      rw [← ints, List.zip_map_left, List.zip_map_right, ← inputs]
      simp [List.map_map, Function.comp_def, ParamWrite.input, Prod.map]
    apply matches_to_locals
    rw [enteredVars, ← wordsFromWrites, List.foldl_map]
    exact matchFinal
  · intro b i outside
    rw [cellsWritten b i outside, cells]
    have notMember : i ∉ clear := by
      intro hit
      obtain ⟨j, hj, loc⟩ := List.mem_range'.mp hit
      simp at loc
      omega
    simp [notMember]

/-- If the instance inherits the function's parameter map, the local image
    in the target entry lemma is exactly the one produced by `BNIL.entry`. -/
theorem veir_enteredVars_eq_entry (p : Program) (id : Nat) (args : List UInt64)
    (f : Function) (frame : Silmaril.Machine.BNIL.Frame) (activation : VeIR.Instance)
    (function : p.functions[id]? = some f) (initialized : entry p id args = .ok frame)
    (params : activation.params = f.params.map (activation.base + ·)) (locals : activation.locals = f.locals) :
    enteredVars activation args = frame.vars := by
  unfold entry at initialized
  rw [function] at initialized
  dsimp only at initialized
  cases first : f.blocks[0]? with
  | none => rw [first] at initialized; cases initialized
  | some b =>
    rw [first] at initialized
    by_cases same : f.params.length = args.length
    · simp only [same, beq_self_eq_true, ite_true] at initialized
      cases Except.ok.inj initialized
      simp [enteredVars, params, locals, List.map_map, Function.comp_def]
    · simp [same] at initialized
      cases initialized

private def phiSource (prev : Option Nat) (phi : Phi) : Except String (Nat × Nat) := do
  let some pred := prev | throw "entry phi"
  let some (_, src) := phi.incoming.find? (·.1 == pred) | throw "missing phi edge"
  return (phi.dst, src)

/-- Resolve every phi source against the same predecessor before any writes. -/
def phiSources (prev : Option Nat) (phis : List Phi) : Except String (List (Nat × Nat)) :=
  phis.mapM (phiSource prev)

/-- Source-side simultaneous copies use the saved source array for every
    right-hand side, including when the source is undefined. -/
@[expose] def applyPhiSlots (old : Array (Option UInt64)) (updates : List (Nat × Nat))
    (initial : Array (Option UInt64)) : Array (Option UInt64) :=
  updates.foldl (fun a (dst, src) => a.set! dst old[src]!) initial

private theorem phiSlots_fold (frame : Silmaril.Machine.BNIL.Frame) (phis : List Phi)
    (seed : Array (Option UInt64)) :
    forIn phis seed (fun phi vars => do
      let some pred := frame.prev | do
        throw "entry phi"
        return .yield vars
      let some (_, src) := phi.incoming.find? (·.1 == pred) | do
        throw "missing phi edge"
        return .yield vars
      return .yield (vars.set! phi.dst frame.vars[src]!)) =
      (phiSources frame.prev phis).map (fun pairs => applyPhiSlots frame.vars pairs seed) := by
  induction phis generalizing seed with
  | nil => rfl
  | cons phi rest ih =>
    simp only [List.forIn_cons, phiSources, List.mapM_cons, phiSource]
    cases predecessor : frame.prev with
    | none => rfl
    | some pred =>
      dsimp only
      simp only [predecessor] at ih
      cases src : phi.incoming.find? (·.1 == pred) with
      | none => rfl
      | some pair =>
        rcases pair with ⟨_, src⟩
        simp only [pure_bind]
        erw [ih]
        change Except.map (applyPhiSlots frame.vars · _) (rest.mapM (phiSource (some pred))) =
          Except.map _ (rest.mapM (phiSource (some pred)) >>= _)
        cases rest.mapM (phiSource (some pred)) <;> rfl

/-- `phiValues` is the simultaneous copy plan with right-hand sides read
    from its original frame. -/
theorem veir_phiValues_eq_slots (frame : Silmaril.Machine.BNIL.Frame) (block : Silmaril.Machine.BNIL.Block) :
    phiValues frame block = (phiSources frame.prev block.phis).map
      (fun pairs => applyPhiSlots frame.vars pairs frame.vars) := by
  unfold phiValues
  simp only [bind_pure]
  exact phiSlots_fold frame block.phis frame.vars

private theorem set_slots_commute {α : Type} (a : Array α) (i j : Nat) (x y : α)
    (diff : i ≠ j) : (a.set! i x).set! j y = (a.set! j y).set! i x := by
  apply Array.ext'
  apply List.ext_getElem?
  intro k
  simp only [Array.getElem?_toList, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
    Array.size_setIfInBounds]
  by_cases ik : i = k <;> by_cases jk : j = k <;> simp_all

private theorem commute_fold (old seed : Array (Option UInt64)) (pairs : List (Nat × Nat))
    (i : Nat) (word : Option UInt64) (outside : i ∉ pairs.map Prod.fst) :
    applyPhiSlots old pairs (seed.set! i word) = (applyPhiSlots old pairs seed).set! i word := by
  induction pairs generalizing seed with
  | nil => rfl
  | cons p rest ih =>
    have ne : i ≠ p.1 := fun eq => outside (List.mem_cons.mpr (.inl eq))
    have tail : i ∉ rest.map Prod.fst := fun hit => outside (List.mem_cons_of_mem _ hit)
    simp only [applyPhiSlots, List.foldl_cons] at ih ⊢
    rw [set_slots_commute seed i p.1 word old[p.2]! ne]
    exact ih _ tail

/-- Distinct phi destinations allow the write pass to reverse the copy order
    as VeIR does when it prepends each saved pair of SSA references. -/
theorem veir_phi_reverse (old seed : Array (Option UInt64)) (pairs : List (Nat × Nat))
    (unique : (pairs.map Prod.fst).Nodup) :
    applyPhiSlots old pairs.reverse seed = applyPhiSlots old pairs seed := by
  induction pairs generalizing seed with
  | nil => rfl
  | cons p rest ih =>
    have ⟨outside, restUnique⟩ := List.nodup_cons.mp (show (p.1 :: rest.map Prod.fst).Nodup from unique)
    have outsideReversed : p.1 ∉ rest.reverse.map Prod.fst := by simpa using outside
    have pass := commute_fold old seed rest.reverse p.1 old[p.2]! outsideReversed
    simp only [applyPhiSlots] at pass
    simp only [List.reverse_cons, applyPhiSlots, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [← pass]
    exact ih _ restUnique

/-- Both SSA values for one phi copy. `dst` and `src` are local indices
    before adding the activation's base. -/
structure PhiCopy where
  dst : Nat
  src : Nat
  word : Ref
  flag : Ref

@[expose] def PhiCopy.capture (c : PhiCopy) (base : Nat) : List Instruction :=
  [.bind c.flag.name (.load .i8 (VeIR.ptrRef s!"%slot_init{base + c.src}")),
   .bind c.word.name (.load .i64 (VeIR.ptrRef s!"%slot{base + c.src}"))]

@[expose] def PhiCopy.write (c : PhiCopy) (base : Nat) : List Instruction :=
  [.store .i64 c.word (VeIR.ptrRef s!"%slot{base + c.dst}"),
   .store .i8 c.flag (VeIR.ptrRef s!"%slot_init{base + c.dst}")]

@[expose] def PhiCopy.indices (c : PhiCopy) : Nat × Nat := (c.dst, c.src)

private abbrev PendingPhi := Nat × Ref × Ref

private def PhiCopy.pending (c : PhiCopy) (base : Nat) : PendingPhi := (base + c.dst, c.word, c.flag)

private theorem appendBind (s t : VeIR.Output) (op : Op) (r : Ref)
    (run : (VeIR.inst op).run s = .ok (r, t)) : InlineEmission s t [.bind r.name op] ∧ r.ty = op.resultType := by
  rw [veir_inst] at run
  cases Except.ok.inj run
  exact ⟨⟨fun b found => by simp [Array.getElem?_modify, found], rfl, ⟨[], by simp⟩, id⟩, rfl⟩

private def capturePhis (base prev : Nat) (phis : List Phi) (initial : List PendingPhi) :
    VeIR.Emit (List PendingPhi) :=
  forIn phis initial fun phi pending => do
    let some (_, src) := phi.incoming.find? (·.1 == prev) | do
      throw "missing phi edge"
      return .yield pending
    let flag ← VeIR.load (initRef (base + src)) .i8
    let word ← VeIR.load (slotRef (base + src))
    return .yield ((base + phi.dst, word, flag) :: pending)

private theorem capturePhis_emission (base prev : Nat) (phis : List Phi) (initial pending : List PendingPhi)
    (s t : VeIR.Output) (ran : (capturePhis base prev phis initial).run s = .ok (pending, t)) :
    ∃ copies : List PhiCopy,
      phiSources (some prev) phis = .ok (copies.map PhiCopy.indices) ∧
      pending = copies.reverse.map (PhiCopy.pending · base) ++ initial ∧
      (∀ c ∈ copies, c.word.ty = .int w64 ∧ c.flag.ty = .int w8) ∧
      InlineEmission s t (copies.flatMap (PhiCopy.capture · base)) := by
  induction phis generalizing s initial with
  | nil => cases Except.ok.inj ran; exact ⟨[], rfl, rfl, by simp, InlineEmission.refl _⟩
  | cons phi rest ih =>
    unfold capturePhis at ran
    rw [List.forIn_cons, StateT.run_bind] at ran
    cases lookup : phi.incoming.find? (·.1 == prev) with
    | none =>
      simp only [lookup] at ran
      change Except.error "missing phi edge" = _ at ran
      cases ran
    | some pair =>
      rcases pair with ⟨_, src⟩
      simp only [lookup, StateT.run_bind, StateT.run_pure] at ran
      obtain ⟨⟨_, afterRead⟩, pairRun, remaining⟩ := veir_except_bind_ok ran
      obtain ⟨⟨flag, flagged⟩, readFlag, more⟩ := veir_except_bind_ok pairRun
      obtain ⟨⟨word, loaded⟩, readWord, finish⟩ := veir_except_bind_ok more
      cases Except.ok.inj finish
      let copy : PhiCopy := ⟨phi.dst, src, word, flag⟩
      obtain ⟨flagCode, flagTyped⟩ := appendBind _ _ _ _ readFlag
      obtain ⟨wordCode, wordTyped⟩ := appendBind _ _ _ _ readWord
      obtain ⟨copies, inputs, schedule, refTypes, tail⟩ :=
        ih (copy.pending base :: initial) loaded remaining
      refine ⟨copy :: copies, ?_, ?_, ?_, (flagCode.trans wordCode).trans tail⟩
      · simp only [phiSources, List.mapM_cons, phiSource, lookup, pure_bind, List.map_cons]
        change (phiSources (some prev) rest >>= _) = _
        rw [inputs]
        rfl
      · rw [schedule]
        simp [List.reverse_cons, List.map_append]
      · intro w mem
        rcases List.mem_cons.mp mem with rfl | other
        · exact ⟨wordTyped, flagTyped⟩
        · exact refTypes w other

private def writePhis (pending : List PendingPhi) : VeIR.Emit PUnit :=
  pending.foldlM (fun (_ : PUnit) (slot, word, flag) => do
    VeIR.store word (slotRef slot)
    VeIR.store flag (initRef slot) .i8) PUnit.unit

private theorem writePhis_emission (base : Nat) (copies : List PhiCopy) (s t : VeIR.Output)
    (ran : (writePhis (copies.map (PhiCopy.pending · base))).run s = .ok (PUnit.unit, t)) :
    InlineEmission s t (copies.flatMap (PhiCopy.write · base)) := by
  induction copies generalizing s with
  | nil => cases Except.ok.inj ran; exact InlineEmission.refl _
  | cons copy rest ih =>
    simp only [List.map_cons, writePhis, List.foldlM_cons, StateT.run_bind] at ran
    obtain ⟨⟨⟨⟩, mid⟩, first, more⟩ := veir_except_bind_ok ran
    obtain ⟨⟨⟨⟩, withWord⟩, word, flag⟩ := veir_except_bind_ok first
    exact ((appendInstruction _ _ _ word).trans (appendInstruction _ _ _ flag)).trans (ih mid more)

/-- A predecessor edge preserves already finished blocks while emitting
    its read pass, write pass, and terminator. -/
theorem veir_edge_mono (site : String) (fn : Function) (base prev target : Nat) :
    EmitMono OpenPoint (VeIR.edge site fn base prev target) (fun _ _ => True) := by
  unfold VeIR.edge
  split
  · next dst _ =>
    have capture (phi : Phi) (pending : List PendingPhi) :
        OpenEmit (do
          let some (_, src) := phi.incoming.find? (·.1 == prev) | do
            throw "missing phi edge"
            return .yield pending
          let slot := base + src
          let flag ← VeIR.load (VeIR.ptrRef s!"%slot_init{slot}") .i8
          let value ← VeIR.load (VeIR.ptrRef s!"%slot{slot}")
          return .yield ((base + phi.dst, value, flag) :: pending) : VeIR.Emit (ForInStep (List PendingPhi))) := by
      split
      · next _ _ =>
        exact openThen (openLoad _ _) fun _ => openThen (openLoad _ _) fun _ => openPure _
      · intro s _ t _ h
        change Except.error "missing phi edge" = _ at h
        cases h
    refine EmitMono.bind (openListLoop _ [] _ (fun phi pending => capture phi pending)) fun pending => ?_
    refine EmitMono.bind (openListLoop pending PUnit.unit _ (fun pair _ => ?_)) fun _ => sealBranch _ _
    exact openThen (openStore _ _ _) fun _ => openThen (openStore _ _ _) fun _ => openPure _
  · intro s _ t _ h
    change Except.error _ = _ at h
    cases h

/-- The exact instructions emitted by a phi edge capture all source flags
    and words before writing any destination, then perform the branch. -/
theorem veir_edge_emitted (site : String) (fn : Function) (base prev target : Nat)
    (s t : VeIR.Output) (before : VeIR.DraftBlock) (current : s.blocks[s.point]? = some before)
    (dst : Silmaril.Machine.BNIL.Block) (destination : fn.blocks.find? (·.label == target) = some dst)
    (built : (VeIR.edge site fn base prev target).run s = .ok ((), t)) :
    ∃ copies : List PhiCopy,
      phiSources (some prev) dst.phis = .ok (copies.map PhiCopy.indices) ∧
      (∀ c ∈ copies, c.word.ty = .int w64 ∧ c.flag.ty = .int w8) ∧
      t.blocks[t.point]? = some {before with
        body := before.body ++
          (copies.flatMap (PhiCopy.capture · base) ++ copies.reverse.flatMap (PhiCopy.write · base)).toArray
        term := some (.br ⟨VeIR.blockName site target, []⟩)} := by
  unfold VeIR.edge at built
  rw [destination] at built
  dsimp only at built
  rw [StateT.run_bind] at built
  obtain ⟨⟨pending, loaded⟩, readRun, remaining⟩ := veir_except_bind_ok built
  obtain ⟨copies, inputs, order, names, readExt⟩ := capturePhis_emission base prev dst.phis [] pending s loaded readRun
  simp only [List.append_nil] at order
  rw [order, StateT.run_bind] at remaining
  obtain ⟨⟨⟨⟩, written⟩, writeRun, branchRun⟩ := veir_except_bind_ok remaining
  have normalized : (forIn (copies.reverse.map (PhiCopy.pending · base)) PUnit.unit
      (fun (pair : PendingPhi) _ => (fun _ => ForInStep.yield PUnit.unit) <$> (do
        VeIR.store pair.2.1 (slotRef pair.1)
        VeIR.store pair.2.2 (initRef pair.1) .i8))).run loaded = .ok (PUnit.unit, written) := by
    simpa only [map_eq_pure_bind, bind_assoc, slotRef, initRef] using writeRun
  rw [List.forIn_yield_eq_foldlM] at normalized
  have eraseUnitMap (emit : VeIR.Emit PUnit) : (fun _ => PUnit.unit) <$> emit = emit := by
    have idEq : (fun (_ : PUnit) => PUnit.unit) = id := by funext v; cases v; rfl
    rw [idEq, id_map]
  simp only [eraseUnitMap] at normalized
  have stores := writePhis_emission base copies.reverse loaded written normalized
  have saved := (readExt.trans stores).block _ current
  cases Except.ok.inj branchRun
  exact ⟨copies, inputs, names, by simp [Array.getElem?_modify, saved]⟩

private def CaptureMatches (old : Array (Option UInt64)) (s : VeIRCore.State) (copy : PhiCopy) : Prop :=
  s.integer w8 copy.flag = .ok (truth old[copy.src]!.isSome) ∧
  ∃ word, s.integer w64 copy.word = .ok word ∧ ∀ val, old[copy.src]! = some val → word = val

private theorem executePhiWrites (slots first base : Nat) (copies : List PhiCopy)
    (s : VeIRCore.State) (old seed : Array (Option UInt64))
    (store : ActivationStorage slots first s) (isLocal : first ≤ base) (fits : base + seed.size ≤ slots)
    (initial : ActivationMatches base seed s) (valid : ∀ c ∈ copies, c.dst < seed.size)
    (captured : ∀ c ∈ copies, CaptureMatches old s c) :
    ∃ t, execBody s (copies.flatMap (PhiCopy.write · base)) = .ok t ∧ t.values = s.values ∧
      ActivationStorage slots first t ∧
      ActivationMatches base (applyPhiSlots old (copies.map PhiCopy.indices) seed) t ∧
      (∀ (b : Buffer), b ≠ .arena → b ≠ .localInit → t.memory[b]? = s.memory[b]?) ∧
      ∀ (b : Buffer) (i : Nat), i < base ∨ base + seed.size ≤ i → backingCell t b i = backingCell s b i := by
  induction copies generalizing s seed with
  | nil => exact ⟨s, rfl, rfl, store, initial, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | cons c rest ih =>
    obtain ⟨flag, word, read, matchesWord⟩ := captured c List.mem_cons_self
    have within := valid c List.mem_cons_self
    obtain ⟨mid, wrote, shape⟩ := veir_store_slot s slots first (base + c.dst) c.word word store (by omega) read
    obtain ⟨marked, wroteInit, marking⟩ := veir_store_init mid slots first (base + c.dst) c.flag _ shape.storage
      (by omega) (by omega) ((index_preserved shape.ssa _ _).trans flag)
    have start := slotSetOptional s mid marked slots first base c.dst seed word old[c.src]! within initial
      matchesWord shape marking
    have same := marking.ssa.trans shape.ssa
    obtain ⟨t, written, ssa, storage, agrees, foreign, outside⟩ := ih marked _ marking.storage
      (by simpa using fits) start (fun c mem => by simpa using valid c (List.mem_cons_of_mem _ mem)) (by
        intro next mem
        obtain ⟨f, v, w, matchWord⟩ := captured next (List.mem_cons_of_mem _ mem)
        exact ⟨(index_preserved same _ _).trans f, v, (index_preserved same _ _).trans w, matchWord⟩)
    refine ⟨t, ?_, ssa.trans same, storage, agrees, ?_, ?_⟩
    · change (execInstruction s (.store .i64 c.word _) >>= fun afterWord =>
        execInstruction afterWord (.store .i8 c.flag _) >>= (execBody · (rest.flatMap (PhiCopy.write · base)))) = _
      rw [wrote]
      change (execInstruction mid (.store .i8 c.flag _) >>= (execBody · (rest.flatMap (PhiCopy.write · base)))) = _
      rw [wroteInit]
      exact written
    · intro b ha hi
      exact (foreign b ha hi).trans ((marking.allocations b hi).trans (shape.allocations b ha))
    · intro b i full
      rw [outside b i (by simpa using full), marking.cells, shape.cells]
      have diff : i ≠ base + c.dst := by omega
      simp [diff]

private theorem match_from_locals {base : Nat} {vars : Array (Option UInt64)} {s : VeIRCore.State}
    (locs : LocalsMatch s base vars) : ActivationMatches base vars s := by
  constructor
  · intro i h
    have atIndex := Array.getElem?_eq_getElem h
    simpa [atIndex, truth] using (locs i vars[i] atIndex).1
  · intro i v got
    exact (locs i _ got).2 _ rfl

/-- The SSA names written by a phi edge's read pass, in execution order. -/
@[expose] def phiCaptureNames (copies : List PhiCopy) : List String :=
  copies.flatMap (fun c => [c.flag.name, c.word.name])

private theorem captureCopy {setup : VeIR.Output} {layout : MemoryLayout} {slots first cap : Nat}
    (blocks : Blocks) (returns base : Nat) (curr : VeIRCore.Frame) (old : Array (Option UInt64)) (c : PhiCopy)
    (fixed : ActivationFixed setup layout slots first cap curr.state) (localBase : first ≤ base)
    (bounded : base + old.size ≤ slots) (fits : c.src < old.size)
    (locals : LocalsMatch curr.state base old) (types : c.word.ty = .int w64 ∧ c.flag.ty = .int w8)
    (different : c.flag.name ≠ c.word.name)
    (protect : ∀ name, RuntimeName setup layout slots first name → name ≠ c.flag.name ∧ name ≠ c.word.name)
    (flagAt : curr.block.body[curr.index]? = some (.bind c.flag.name (.load .i8 (initRef (base + c.src)))))
    (wordAt : curr.block.body[curr.index + 1]? = some (.bind c.word.name (.load .i64 (slotRef (base + c.src))))) :
    ∃ next, ScopedSteps blocks returns (fun name => name = c.flag.name ∨ name = c.word.name) curr 2 next ∧
      next.block = curr.block ∧ next.index = curr.index + 2 ∧ next.state.memory = curr.state.memory ∧
      ActivationFixed setup layout slots first cap next.state ∧
      LocalsMatch next.state base old ∧ CaptureMatches old next.state c := by
  let i := base + c.src
  have hi : i < slots := by dsimp [i]; omega
  have atSource : old[c.src]? = some old[c.src]! := by rw [getElem!_pos old c.src fits, Array.getElem?_eq_getElem fits]
  have matchEarlier := locals c.src _ atSource
  have flagRead := veir_local_flag_eval fixed i (by dsimp [i]; omega) hi _ matchEarlier
  obtain ⟨withFlag, flagStep, flagBlock, flagIndex, flagMemory, flagBinding⟩ :=
    veir_readonly_bind_steps blocks returns curr c.flag.name _ _ flagAt flagRead
  have fixedFlag := fixed.ofScopedSteps flagMemory flagStep (fun name required => (protect name required).1)
  obtain ⟨arena, hasArena, arenaTy, sized, wordDefined⟩ := fixedFlag.arena
  obtain ⟨word, inCell⟩ := Option.isSome_iff_exists.mp (wordDefined i hi)
  have ptr := veir_pointer_of_value (fixedFlag.slotPtrs i hi)
  have backing : backingCell withFlag.state .arena i = some word := by simp [backingCell, hasArena, inCell]
  have wordEval := veir_load_backingCell withFlag.state _ .i64 .arena i arena ptr hasArena arenaTy (sized ▸ hi)
  rw [backing] at wordEval
  have wordAt' : withFlag.block.body[withFlag.index]? = some (.bind c.word.name (.load .i64 (slotRef i))) := by
    simpa only [i, flagBlock, flagIndex] using wordAt
  obtain ⟨out, wordStep, wordBlock, wordIndex, wordMemory, wordBinding⟩ :=
    veir_readonly_bind_steps blocks returns withFlag c.word.name _ _ wordAt' wordEval
  have fixedWord := fixedFlag.ofScopedSteps wordMemory wordStep (fun name required => (protect name required).2)
  have safeFlag := wordStep.frame c.flag.name different
  have liveFlag := veir_integer_of_value types.2 (safeFlag.trans flagBinding)
  have liveWord := veir_integer_of_value types.1 wordBinding
  refine ⟨out, (flagStep.monoWrites (fun _ eq => Or.inl eq)).trans (wordStep.monoWrites (fun _ eq => Or.inr eq)),
    wordBlock.trans flagBlock, ?_, wordMemory.trans flagMemory, fixedWord,
    locals.ofMemoryEq (wordMemory.trans flagMemory), liveFlag, word, liveWord, ?_⟩
  · omega
  · intro v known
    have matchFlag := (locals.ofMemoryEq flagMemory) c.src _ atSource
    have canonical := matchFlag.2 v known
    exact Option.some.inj (backing.symm.trans canonical)

private theorem captureSteps {setup : VeIR.Output} {layout : MemoryLayout} {slots first cap : Nat}
    (blocks : Blocks) (returns base : Nat) (start : VeIRCore.Frame) (old : Array (Option UInt64))
    (copies : List PhiCopy) (tail : List Instruction)
    (fixed : ActivationFixed setup layout slots first cap start.state) (locals : LocalsMatch start.state base old)
    (localBase : first ≤ base) (fits : base + old.size ≤ slots)
    (sources : ∀ c ∈ copies, c.src < old.size)
    (types : ∀ c ∈ copies, c.word.ty = .int w64 ∧ c.flag.ty = .int w8)
    (names : (phiCaptureNames copies).Nodup)
    (protect : ∀ name, RuntimeName setup layout slots first name → name ∉ phiCaptureNames copies)
    (atStart : ∀ j, start.block.body[start.index + j]? = ((copies.flatMap (PhiCopy.capture · base)) ++ tail)[j]?) :
    ∃ out, ScopedSteps blocks returns (· ∈ phiCaptureNames copies) start (2 * copies.length) out ∧
      out.block = start.block ∧ out.index = start.index + 2 * copies.length ∧
      out.state.memory = start.state.memory ∧ ActivationFixed setup layout slots first cap out.state ∧
      (∀ c ∈ copies, CaptureMatches old out.state c) := by
  induction copies generalizing start with
  | nil => exact ⟨start, .refl _, rfl, (by simp), rfl, fixed, by simp⟩
  | cons c rest ih =>
    have headNames : (c.flag.name :: c.word.name :: phiCaptureNames rest).Nodup := names
    obtain ⟨flagUnique, laterUnique⟩ := List.nodup_cons.mp headNames
    obtain ⟨wordUnique, restUnique⟩ := List.nodup_cons.mp laterUnique
    have distinct : c.flag.name ≠ c.word.name := fun eq => flagUnique (List.mem_cons.mpr (.inl eq))
    have flagSafe : c.flag.name ∉ phiCaptureNames rest := fun mem => flagUnique (List.mem_cons_of_mem _ mem)
    have readSafe name (h : RuntimeName setup layout slots first name) : name ≠ c.flag.name ∧ name ≠ c.word.name :=
      ⟨fun eq => protect name h (List.mem_cons.mpr (.inl eq)),
       fun eq => protect name h (List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl eq)))⟩
    obtain ⟨mid, firstSteps, midBlock, midIndex, unchanged, midFixed, midLocals, captured⟩ :=
      captureCopy blocks returns base start old c fixed localBase fits (sources c List.mem_cons_self) locals
        (types c List.mem_cons_self) distinct readSafe
        (by simpa [PhiCopy.capture, initRef] using atStart 0) (by simpa [PhiCopy.capture, slotRef] using atStart 1)
    have tailIndices j : mid.block.body[mid.index + j]? = ((rest.flatMap (PhiCopy.capture · base)) ++ tail)[j]? := by
      have h := atStart (j + 2)
      have idx : start.index + (j + 2) = mid.index + j := by omega
      rw [idx, ← midBlock] at h
      simpa [PhiCopy.capture] using h
    obtain ⟨out, lastSteps, outBlock, outIndex, outMemory, outFixed, captureTail⟩ :=
      ih mid midFixed midLocals (fun p mem => sources p (List.mem_cons_of_mem _ mem))
        (fun p mem => types p (List.mem_cons_of_mem _ mem)) restUnique
        (fun n h mem => protect n h (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))) tailIndices
    have scopeFirst := firstSteps.monoWrites (writes' := (· ∈ phiCaptureNames (c :: rest))) (by
      intro n written
      rcases written with eq | eq
      · exact List.mem_cons.mpr (.inl eq)
      · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl eq)))
    have scopeLast := lastSteps.monoWrites (writes' := (· ∈ phiCaptureNames (c :: rest))) (by
      intro n written
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ written))
    refine ⟨out, ?_, outBlock.trans midBlock, ?_, outMemory.trans unchanged, outFixed, ?_⟩
    · have joined := scopeFirst.trans scopeLast
      have lengthEq : 2 * (c :: rest).length = 2 + 2 * rest.length := by simp [Nat.mul_succ, Nat.add_comm]
      simpa only [lengthEq] using joined
    · simp only [List.length_cons]; omega
    · intro next mem
      rcases List.mem_cons.mp mem with rfl | later
      · obtain ⟨flag, v, word, matchWord⟩ := captured
        exact ⟨(veir_integer_congr _ _ (lastSteps.frame _ flagSafe)).trans flag,
          v, (veir_integer_congr _ _ (lastSteps.frame _ wordUnique)).trans word, matchWord⟩
      · exact captureTail next later

private def definitionName : Instruction → Option String
  | .bind name _ => some name
  | .store .. => none

private theorem captures_defs (base : Nat) (copies : List PhiCopy) :
    (copies.flatMap (PhiCopy.capture · base)).filterMap definitionName = phiCaptureNames copies := by
  induction copies with
  | nil => rfl
  | cons _ _ ih =>
    simp [List.flatMap_cons, PhiCopy.capture, definitionName, phiCaptureNames] at ih ⊢
    exact ih

private theorem writes_defs (base : Nat) (copies : List PhiCopy) :
    (copies.flatMap (PhiCopy.write · base)).filterMap definitionName = [] := by
  induction copies with
  | nil => rfl
  | cons _ _ ih => simpa [List.flatMap_cons, List.filterMap_append, PhiCopy.write, definitionName] using ih

private theorem captures_len (base : Nat) (copies : List PhiCopy) :
    (copies.flatMap (PhiCopy.capture · base)).length = 2 * copies.length := by
  induction copies with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.mul_succ]
    rw [Nat.add_comm]
    rfl

private theorem active_in_module (b : VeIRCore.Block) (name : String) (mod : VeIRModule) (blocks : Blocks)
    (blockMap : buildBlockMap mod.blocks = .ok blocks) (lookup : blocks[name]? = some b) :
    b ∈ mod.blocks.toList := by
  have facts := veir_buildBlockMap_sound _ _ blockMap
  by_cases existsLabel : name ∈ mod.blocks.toList.map (·.label)
  · obtain ⟨other, mem, label⟩ := List.mem_map.mp existsLabel
    rw [← label] at lookup
    have eq := Option.some.inj (lookup.symm.trans (facts.2.1 other mem))
    exact eq ▸ mem
  · rw [facts.2.2 name existsLabel] at lookup
    cases lookup

private theorem scoped_edge_names (setup : VeIR.Output) (layout : MemoryLayout) (slots first : Nat)
    (mod : VeIRModule) (seen : Std.HashSet String) (edgeBlock header : VeIRCore.Block)
    (checked : checkDefinitions mod.blocks = .ok seen) (headerAt : mod.blocks[0]? = some header)
    (edgeIn : edgeBlock ∈ mod.blocks.toList) (notHeader : edgeBlock.label ≠ header.label)
    (headerDefs : ∀ name, RuntimeName setup layout slots first name → name ∈ header.definitions) :
    edgeBlock.definitions.Nodup ∧ ∀ name, RuntimeName setup layout slots first name → name ∉ edgeBlock.definitions := by
  have unique := veir_checkDefinitions_sound _ _ checked
  have blockwise := List.pairwise_flatMap.mp (List.nodup_iff_pairwise_ne.mp unique)
  refine ⟨List.nodup_iff_pairwise_ne.mpr (blockwise.1 _ edgeIn), ?_⟩
  cases len : mod.blocks.toList with
  | nil => rw [len] at edgeIn; cases edgeIn
  | cons b rest =>
    have first : b = header := by
      rw [← Array.getElem?_toList, len] at headerAt
      exact Option.some.inj headerAt
    subst b
    rw [len] at blockwise edgeIn
    have other : edgeBlock ∈ rest := by
      rcases List.mem_cons.mp edgeIn with eq | later
      · exact False.elim (notHeader (congrArg VeIRCore.Block.label eq))
      · exact later
    have disjoint := (List.pairwise_cons.mp blockwise.2).1 _ other
    exact fun name fixed redef => disjoint name (headerDefs name fixed) name redef rfl

/-- The lowered predecessor edge executes a simultaneous copy, retaining
    undefined locals as undefined. The fixed names are all defined in the
    header. Global SSA uniqueness supplies the capture pass's frame property. -/
theorem veir_edge_steps {setup body : VeIR.Output} {mod : VeIRModule} {blocks : Blocks}
    (assembly : BodyAssembly setup body mod blocks) (s t : VeIR.Output) (start : VeIRCore.Frame)
    (site : String) (fn : Function) (base prev target : Nat) (dst : Silmaril.Machine.BNIL.Block)
    (layout : MemoryLayout) (slots first capacity : Nat) (old : Array (Option UInt64))
    (point : AtPoint blocks s start) (extension : OutputExtends t body)
    (built : (VeIR.edge site fn base prev target).run s = .ok ((), t))
    (found : fn.blocks.find? (·.label == target) = some dst)
    (pairs : List (Nat × Nat)) (sources : phiSources (some prev) dst.phis = .ok pairs)
    (unique : (pairs.map Prod.fst).Nodup) (bounded : ∀ p ∈ pairs, p.1 < old.size ∧ p.2 < old.size)
    (fixed : ActivationFixed setup layout slots first capacity start.state)
    (locals : LocalsMatch start.state base old) (isLocal : first ≤ base) (fits : base + old.size ≤ slots)
    (seen : Std.HashSet String) (checked : checkDefinitions mod.blocks = .ok seen)
    (header : VeIRCore.Block) (headerAt : mod.blocks[0]? = some header) (notHeader : start.block.label ≠ header.label)
    (fixedInHeader : ∀ name, RuntimeName setup layout slots first name → name ∈ header.definitions)
    (endBlock : VeIRCore.Block) (resolve : blocks[VeIR.blockName site target]? = some endBlock) (noArgs : endBlock.args = []) :
    ∃ fuel out, Steps blocks mod.returnCount start fuel ⟨endBlock, 0, out⟩ ∧
      LocalsMatch out base (applyPhiSlots old pairs old) ∧ ActivationFixed setup layout slots first capacity out ∧
      (∀ (b : Buffer), b ≠ .arena → b ≠ .localInit → out.memory[b]? = start.state.memory[b]?) ∧
      ∀ (b : Buffer) (i : Nat), i < base ∨ base + old.size ≤ i → backingCell out b i = backingCell start.state b i := by
  obtain ⟨before, current, inMap, startIndex⟩ := point
  obtain ⟨copies, readInputs, types, emitted⟩ := veir_edge_emitted site fn base prev target s t before
    current dst found built
  have pairsEq : copies.map PhiCopy.indices = pairs := Except.ok.inj (readInputs.symm.trans sources)
  let readOps := copies.flatMap (PhiCopy.capture · base)
  let writeOps := copies.reverse.flatMap (PhiCopy.write · base)
  let bodyOps := readOps ++ writeOps
  obtain ⟨closed, closedMap, _, _, closedBlock⟩ := veir_finish_body_prefix t setup body mod mod.returnCount
    t.point _ blocks assembly.header extension emitted assembly.assembly assembly.blockMap
  have blockEq : start.block = ⟨before.label, before.args, before.body ++ bodyOps.toArray,
      .br ⟨VeIR.blockName site target, []⟩⟩ := (Option.some.inj (inMap.symm.trans closedMap)).trans (closedBlock _ rfl)
  have captureDecls : start.block.definitions = before.args.map (·.name) ++
      (before.body.toList.filterMap definitionName ++ phiCaptureNames copies) := by
    simp only [blockEq, VeIRCore.Block.definitions, Array.toList_append,
      bodyOps, List.filterMap_append]
    change _ ++ (_ ++ (_ ++ _)) = _
    change _ ++ (_ ++ ((readOps.filterMap definitionName) ++ (writeOps.filterMap definitionName))) = _
    rw [captures_defs, writes_defs, List.append_nil]
    rfl
  have ⟨defs, disjoint⟩ := scoped_edge_names setup layout slots first mod seen start.block header checked headerAt
    (active_in_module _ _ _ _ assembly.blockMap inMap) notHeader fixedInHeader
  have uniqueCaptures : (phiCaptureNames copies).Nodup := by
    rw [captureDecls] at defs
    exact (List.nodup_append.mp (List.nodup_append.mp defs).2.1).2.1
  have fixedSafe : ∀ name, RuntimeName setup layout slots first name → name ∉ phiCaptureNames copies := by
    intro name runtime mem
    apply disjoint name runtime
    rw [captureDecls]
    exact List.mem_append_right _ (List.mem_append_right _ mem)
  have atStart : ∀ j, start.block.body[start.index + j]? = bodyOps[j]? := by
    intro j
    rw [blockEq, startIndex, Array.getElem?_append_right (Nat.le_add_right _ _)]
    simp
  have relatedPair (c : PhiCopy) (mem : c ∈ copies) : c.dst < old.size ∧ c.src < old.size := by
    have covered : c.indices ∈ pairs := by rw [← pairsEq]; exact List.mem_map_of_mem mem
    exact bounded c.indices covered
  obtain ⟨captured, readSteps, sameBlock, nextIndex, sameMem, fixedCaptured, vals⟩ :=
    captureSteps blocks mod.returnCount base start old copies writeOps fixed locals isLocal fits
      (fun c mem => (relatedPair c mem).2) types uniqueCaptures fixedSafe atStart
  have atStores : ∀ j, captured.block.body[captured.index + j]? = writeOps[j]? := by
    intro j
    rw [sameBlock, nextIndex, ← captures_len base copies]
    have readSize : readOps.length ≤ readOps.length + j := Nat.le_add_right _ _
    have rest := atStart (readOps.length + j)
    change _ = (readOps ++ writeOps)[readOps.length + j]? at rest
    rw [List.getElem?_append_right readSize, Nat.add_sub_cancel_left] at rest
    simpa only [readOps, Nat.add_assoc] using rest
  obtain ⟨out, writes, stillSsa, storage, values, foreign, outside⟩ :=
    executePhiWrites slots first base copies.reverse captured.state old old (activationStorage_fixed fixedCaptured)
      isLocal fits (match_from_locals (locals.ofMemoryEq sameMem))
      (fun c mem => (relatedPair c (List.mem_reverse.mp mem)).1)
      (fun c mem => vals c (List.mem_reverse.mp mem))
  have stores := execBody_steps blocks mod.returnCount captured writeOps out (fun j _ h => (atStores j).trans h) writes
  let last := {captured with index := captured.index + writeOps.length, state := out}
  have branch : step blocks mod.returnCount last = .ok (.next ⟨endBlock, 0, out⟩) := by
    apply step_br_empty (by simpa [last] using atStores writeOps.length) _ resolve noArgs
    simp [last, sameBlock, blockEq]
  refine ⟨_, out, (readSteps.steps.trans stores).trans (.next branch (.refl _)), ?_,
    restore_fixed fixedCaptured storage stillSsa foreign, ?_, ?_⟩
  · apply matches_to_locals
    rw [List.map_reverse, pairsEq, veir_phi_reverse old old pairs unique] at values
    exact values
  · intro b ha hi
    rw [foreign b ha hi, sameMem]
  · intro b i h
    rw [outside b i h]
    simp [backingCell, sameMem]

/-- The exact cells written on assignment and return. Result slots below the
    local slice require only a word store. Local result slots also need their
    definedness flag, which a caller will read after the callee returns. -/
structure WriteLocalMatches (first slot : Nat) (word : UInt64) (before after : VeIRCore.State) : Prop where
  ssa : after.values = before.values
  foreign : ∀ (b : Buffer), b ≠ .arena → b ≠ .localInit → after.memory[b]? = before.memory[b]?
  wordCells : ∀ i, backingCell after .arena i = if i = slot then some word else backingCell before .arena i
  flagCells : ∀ i, backingCell after .localInit i =
    if first ≤ slot ∧ i = slot then some 1 else backingCell before .localInit i

/-- A local write preserves the value and definedness of every other slot. -/
theorem WriteLocalMatches.frameCell {first slot : Nat} {word : UInt64} {before after : VeIRCore.State}
    (written : WriteLocalMatches first slot word before after) (buffer : Buffer) (i : Nat) (other : i ≠ slot) :
    backingCell after buffer i = backingCell before buffer i := by
  cases buffer with
  | arena => rw [written.wordCells, ite_eq_right other]
  | localInit => simp [written.flagCells, other]
  | trace => simp only [backingCell, written.foreign .trace (by decide) (by decide)]
  | byteInit => simp only [backingCell, written.foreign .byteInit (by decide) (by decide)]
  | region n =>
    simp only [backingCell, written.foreign (.region n) (by intro h; cases h) (by intro h; cases h)]

private theorem reserved_write_emission (s t : VeIR.Output) (slot : Nat) (arg : Ref)
    (reserved : slot < s.firstLocalSlot) (built : (VeIR.writeLocal slot arg).run s = .ok ((), t)) :
    InlineEmission s t [.store .i64 arg (slotRef slot)] := by
  unfold VeIR.writeLocal at built
  rw [StateT.run_bind] at built
  obtain ⟨⟨_, mid⟩, write, rest⟩ := veir_except_bind_ok built
  have word := appendInstruction s mid (.store .i64 arg (slotRef slot)) write
  have below : ¬ mid.firstLocalSlot ≤ slot := by rw [word.firstLocalSlot]; omega
  rw [StateT.run_bind, StateT.run_get, pure_bind] at rest
  simp only [ge_iff_le, below, ite_false] at rest
  cases Except.ok.inj rest
  exact ⟨word.block, word.firstLocalSlot, word.constants, word.declared⟩

/-- Execute the actual emitted stores to a local or reserved result slot.
    Every other backing cell and every SSA lookup retain their values. -/
theorem veir_writeLocal_steps {setup body : VeIR.Output} {mod : VeIRModule} {blocks : Blocks}
    (assembly : BodyAssembly setup body mod blocks) (s t : VeIR.Output) (start : VeIRCore.Frame)
    (layout : MemoryLayout) (slots first capacity slot : Nat) (arg : Ref) (word : UInt64)
    (point : AtPoint blocks s start) (extension : OutputExtends t body)
    (pool : ConstantsDeclared s) (constantPrefix : t.constantDecls.toList <+: setup.constantDecls.toList)
    (firstSlot : s.firstLocalSlot = first) (bounded : slot < slots)
    (fixed : ActivationFixed setup layout slots first capacity start.state) (live : start.state.integer w64 arg = .ok word)
    (built : (VeIR.writeLocal slot arg).run s = .ok ((), t)) :
    ∃ fuel after, Steps blocks mod.returnCount start fuel after ∧ AtPoint blocks t after ∧
      ActivationFixed setup layout slots first capacity after.state ∧ WriteLocalMatches first slot word start.state after.state := by
  have conclude (ops : List Instruction) (out : VeIRCore.State)
      (emitted : InlineEmission s t ops) (executed : execBody start.state ops = .ok out)
      (storage : ActivationStorage slots first out) (related : WriteLocalMatches first slot word start.state out) :
      ∃ fuel after, Steps blocks mod.returnCount start fuel after ∧ AtPoint blocks t after ∧
        ActivationFixed setup layout slots first capacity after.state ∧ WriteLocalMatches first slot word start.state after.state := by
    obtain ⟨before, found, mapped, index⟩ := point
    let draft : VeIR.DraftBlock := {before with body := before.body ++ ops.toArray}
    have foundDraft : t.blocks[t.point]? = some draft := emitted.block _ found
    obtain ⟨target, targetAt, _, code, _⟩ := veir_finish_body_prefix t setup body mod mod.returnCount t.point draft blocks
      assembly.header extension foundDraft assembly.assembly assembly.blockMap
    have same : target = start.block := Option.some.inj (targetAt.symm.trans mapped)
    have suffix (j : Nat) (instr : Instruction) (inCode : ops[j]? = some instr) :
        start.block.body[start.index + j]? = some instr := by
      rw [← same, index]
      apply code
      change (before.body ++ ops.toArray)[before.body.size + j]? = some instr
      rw [Array.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      simpa using inCode
    have steps := execBody_steps blocks mod.returnCount start ops out suffix executed
    refine ⟨_, _, steps, ⟨draft, foundDraft, mapped, ?_⟩,
      restore_fixed fixed storage related.ssa related.foreign, related⟩
    change start.index + ops.length = draft.body.size
    simp only [draft, index, Array.size_append, List.size_toArray]
  obtain ⟨mid, writeWord, words⟩ := veir_store_slot start.state slots first slot arg word
    (activationStorage_fixed fixed) bounded live
  change execInstruction start.state (.store .i64 arg (slotRef slot)) = .ok mid at writeWord
  by_cases localSlot : first ≤ slot
  · obtain ⟨param, pair, oneDecl, code⟩ := appendWriteLocal s t slot arg (firstSlot ▸ localSlot) pool built
    obtain ⟨slot', arg', one⟩ := param
    have pairEq : (slot', arg') = (slot, arg) := pair
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj pairEq
    subst slot'
    subst arg'
    have oneLive := flagLive constantPrefix fixed.constants oneDecl (by decide)
    obtain ⟨out, writeFlag, flags⟩ := veir_store_init mid slots first slot one 1 words.storage localSlot bounded
      ((index_preserved words.ssa w8 one).trans oneLive)
    refine conclude _ out code ?_ flags.storage ⟨flags.ssa.trans words.ssa, ?_, ?_, ?_⟩
    · change (execInstruction start.state (.store .i64 arg (slotRef slot)) >>= fun next =>
          execInstruction next (.store .i8 one (initRef slot)) >>= pure) = .ok out
      change execInstruction mid (.store .i8 one (initRef slot)) = .ok out at writeFlag
      rw [writeWord]
      change (execInstruction mid (.store .i8 one (initRef slot)) >>= pure) = .ok out
      rw [writeFlag]
      rfl
    · intro b arena init
      exact (flags.allocations b init).trans (words.allocations b arena)
    · intro i
      rw [flags.cells, words.cells]
      simp
    · intro i
      rw [flags.cells, words.cells]
      simp [localSlot]
  · have code := reserved_write_emission s t slot arg (by omega) built
    refine conclude _ mid code ?_ words.storage ⟨words.ssa, fun b h _ => words.allocations b h, ?_, ?_⟩
    · change (execInstruction start.state (.store .i64 arg (slotRef slot)) >>= pure) = .ok mid
      rw [writeWord]
      rfl
    · intro i
      simpa using words.cells .arena i
    · intro i
      simpa [localSlot] using words.cells .localInit i

/-- Assigning a local installs the just-written SSA value in the active
    block's cache and leaves every other cache entry in place. -/
theorem veir_writeLocal_cache (s t : VeIR.Output) (slot : Nat) (arg : Ref)
    (built : (VeIR.writeLocal slot arg).run s = .ok ((), t)) :
    t.localValues = s.localValues.insert slot arg := by
  unfold VeIR.writeLocal at built
  simp only [StateT.run_bind, StateT.run_get] at built
  obtain ⟨⟨⟨⟩, mid⟩, storeRun, rest⟩ := veir_except_bind_ok built
  cases Except.ok.inj storeRun
  simp only [pure_bind] at rest
  split at rest
  · simp only [StateT.run_bind] at rest
    obtain ⟨⟨one, named⟩, oneRun, tail⟩ := veir_except_bind_ok rest
    obtain ⟨⟨⟨⟩, stored⟩, flagRun, done⟩ := veir_except_bind_ok tail
    cases Except.ok.inj flagRun
    cases Except.ok.inj done
    unfold VeIR.constant at oneRun
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at oneRun
    split at oneRun
    · cases Except.ok.inj oneRun
      rfl
    · cases h : Width.checked 8 with
      | error msg => rw [h] at oneRun; cases oneRun
      | ok w => rw [h] at oneRun; cases Except.ok.inj oneRun; rfl
  · cases Except.ok.inj rest
    rfl

/-- Compose expression execution with the stores and cache update of a
    lowered assignment. The result corresponds to the source local update,
    and all other slot and buffer cells are framed by `WriteLocalMatches`. -/
theorem veir_assignment_suffix_steps {setup body : VeIR.Output} {mod : VeIRModule} {blocks : Blocks}
    (assembly : BodyAssembly setup body mod blocks) (s t : VeIR.Output) (start : VeIRCore.Frame)
    (layout : MemoryLayout) (slots first capacity base dst : Nat) (vars : Array (Option UInt64))
    (arg : Ref) (word : UInt64)
    (point : AtPoint blocks s start) (extension : OutputExtends t body)
    (pool : ConstantsDeclared s) (constantPrefix : t.constantDecls.toList <+: setup.constantDecls.toList)
    (firstSlot : s.firstLocalSlot = first) (slice : first ≤ base) (fits : base + vars.size ≤ slots)
    (bound : dst < vars.size) (fixed : ActivationFixed setup layout slots first capacity start.state)
    (localsMatch : LocalsMatch start.state base vars) (cache : CacheMatches s start.state base vars)
    (live : start.state.integer w64 arg = .ok word)
    (built : (VeIR.writeLocal (base + dst) arg).run s = .ok ((), t)) :
    ∃ fuel after, Steps blocks mod.returnCount start fuel after ∧ AtPoint blocks t after ∧
      ActivationFixed setup layout slots first capacity after.state ∧
      LocalsMatch after.state base (vars.set! dst (some word)) ∧
      CacheMatches t after.state base (vars.set! dst (some word)) ∧
      WriteLocalMatches first (base + dst) word start.state after.state := by
  obtain ⟨fuel, after, steps, reached, fixedAfter, stored⟩ := veir_writeLocal_steps assembly s t start layout
    slots first capacity (base + dst) arg word point extension pool constantPrefix firstSlot (by omega) fixed live built
  have updated := veir_writeLocal_cache s t (base + dst) arg built
  have targetRead : after.state.integer w64 arg = .ok word :=
    (index_preserved stored.ssa w64 arg).trans live
  refine ⟨fuel, after, steps, reached, fixedAfter, ?_, ?_, stored⟩
  · intro index value input
    by_cases same : index = dst
    · subst index
      rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt bound] at input
      cases Option.some.inj input
      refine ⟨?_, ?_⟩
      · rw [stored.flagCells]
        simp [show first ≤ base + dst by omega, truth]
      · intro w eq
        cases Option.some.inj eq
        rw [stored.wordCells, ite_eq_left rfl]
    · have old : vars[index]? = some value := by simpa [same, Ne.symm same] using input
      obtain ⟨flag, data⟩ := localsMatch index value old
      refine ⟨?_, ?_⟩
      · rw [stored.flagCells]
        simpa [same] using flag
      · intro w eq
        rw [stored.wordCells]
        simpa [same] using data w eq
  · intro index value ref input present
    rw [updated] at present
    by_cases same : index = dst
    · subst index
      rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt bound] at input
      cases Option.some.inj input
      have refEq : arg = ref := by simpa using present
      exact ⟨word, rfl, refEq ▸ targetRead⟩
    · have old : vars[index]? = some value := by simpa [same, Ne.symm same] using input
      have prior : s.localValues[base + index]? = some ref := by simpa [Std.HashMap.getElem?_insert, same, Ne.symm same] using present
      obtain ⟨w, eq, read⟩ := cache index value ref old prior
      exact ⟨w, eq, (index_preserved stored.ssa w64 ref).trans read⟩

/-- A closed no-argument edge moves control while preserving the whole
    target state. This includes explicit source traps and return edges. -/
theorem veir_branch_steps {setup body : VeIR.Output} {mod : VeIRModule} {blocks : Blocks}
    (assembly : BodyAssembly setup body mod blocks) (s t : VeIR.Output) (start : VeIRCore.Frame)
    (label : String) (dest : VeIRCore.Block) (point : AtPoint blocks s start) (extension : OutputExtends t body)
    (built : (VeIR.branch label).run s = .ok ((), t)) (mapped : blocks[label]? = some dest) (noArgs : dest.args = []) :
    Steps blocks mod.returnCount start 1 ⟨dest, 0, start.state⟩ := by
  obtain ⟨before, found, active, index⟩ := point
  cases Except.ok.inj built
  let closed : VeIR.DraftBlock := {before with term := some (.br ⟨label, []⟩)}
  have hasTerm : (s.blocks.modify s.point fun b => {b with term := closed.term})[s.point]? = some closed := by
    simp [closed, Array.getElem?_modify, found]
  obtain ⟨lowered, resolved, _, _, blockEq⟩ := veir_finish_body_prefix _ setup body mod mod.returnCount s.point
    closed blocks assembly.header extension hasTerm assembly.assembly assembly.blockMap
  have compiled : start.block = ⟨before.label, before.args, before.body, .br ⟨label, []⟩⟩ :=
    (Option.some.inj (active.symm.trans resolved)).trans (blockEq _ rfl)
  exact .next (step_br_empty (by rw [compiled, index]; simp) (by rw [compiled]) mapped noArgs) (.refl _)

/-- The return suffix writes exactly the destination word and, for a local
    result, its definedness flag. It then transfers to the caller continuation
    with every other slot and all source memory intact. -/
theorem veir_return_suffix_steps {setup body : VeIR.Output} {mod : VeIRModule} {blocks : Blocks}
    (assembly : BodyAssembly setup body mod blocks) (s t : VeIR.Output) (start : VeIRCore.Frame)
    (layout : MemoryLayout) (slots first capacity slot : Nat) (arg : Ref) (word : UInt64)
    (label : String) (dest : VeIRCore.Block) (point : AtPoint blocks s start) (opened : OpenPoint s)
    (extension : OutputExtends t body) (pool : ConstantsDeclared s)
    (constantPrefix : t.constantDecls.toList <+: setup.constantDecls.toList)
    (firstSlot : s.firstLocalSlot = first) (bounded : slot < slots)
    (fixed : ActivationFixed setup layout slots first capacity start.state) (live : start.state.integer w64 arg = .ok word)
    (built : ((do VeIR.writeLocal slot arg; VeIR.branch label : VeIR.Emit Unit).run s) = .ok ((), t))
    (mapped : blocks[label]? = some dest) (noArgs : dest.args = []) :
    ∃ fuel out, Steps blocks mod.returnCount start fuel ⟨dest, 0, out⟩ ∧
      ActivationFixed setup layout slots first capacity out ∧ WriteLocalMatches first slot word start.state out := by
  rw [StateT.run_bind] at built
  obtain ⟨⟨⟨⟩, written⟩, writeRun, branchRun⟩ := veir_except_bind_ok built
  obtain ⟨_, stillOpen⟩ := openWriteLocal slot arg _ _ _ opened writeRun
  obtain ⟨closed, _⟩ := veir_terminate_mono (.br ⟨label, []⟩) _ _ _ stillOpen branchRun
  obtain ⟨_, after, ran, reach, boundedState, write⟩ := veir_writeLocal_steps assembly s written start layout
    slots first capacity slot arg word point (closed.trans extension) pool (closed.constants.trans constantPrefix)
    firstSlot bounded fixed live writeRun
  have branch := veir_branch_steps assembly written t after label dest reach extension branchRun mapped noArgs
  exact ⟨_, after.state, ran.trans branch, boundedState, write⟩

/-- A semantic trap has reached the application's trap block without
    triggering an error in the target interpreter. -/
@[expose] def AtTrap (blocks : Blocks) (f : VeIRCore.Frame) : Prop :=
  blocks["trap"]? = some f.block ∧ f.index = 0

/-- The trap continuation can safely execute the finish block using the
    same allocated buffers, initialized backing cells and hoisted constants. -/
@[expose] def ActivationTrap (blocks : Blocks) (setup : VeIR.Output) (layout : MemoryLayout)
    (slots first capacity : Nat) (f : VeIRCore.Frame) : Prop :=
  AtTrap blocks f ∧ ActivationFixed setup layout slots first capacity f.state

private theorem firstOverflow {p : Program} {layout : MemoryLayout} {tag : UInt64}
    {start final : SourceConfig} {fuel cap : Nat} (steps : SourceSteps p layout tag start fuel final)
    (before : start.state.trace.size ≤ cap) (after : cap < final.state.trace.size) :
    ∃ n last next, SourceSteps p layout tag start n last ∧ last.state.trace.size = cap ∧
      sourceStep p layout tag last = .ok (.next next) ∧ next.state.trace.size = cap + 1 := by
  induction steps with
  | refl => omega
  | next one tail ih =>
    rename_i current intermediate final _
    by_cases fits : intermediate.state.trace.size ≤ cap
    · obtain ⟨n, last, next, earlier, full, transition, overflow⟩ := ih fits after
      exact ⟨n + 1, last, next, .next one earlier, full, transition, overflow⟩
    · obtain same | ⟨_, append⟩ := veir_sourceStep_trace p layout tag current (.next intermediate) one
      · change intermediate.state.trace = current.state.trace at same
        rw [same] at fits
        contradiction
      · change intermediate.state.trace = current.state.trace.push _ at append
        have size := congrArg Array.size append
        rw [Array.size_push] at size
        exact ⟨0, current, intermediate, .refl _, by omega, one, by omega⟩

/-- Compose one activation from its per-transition simulations. If a source
    semantic error follows a trace overflow, execution reaches the earlier
    overflow trap. The transition premises are discharged against the
    emitted statements and the shared access runtime. -/
theorem veir_activation_of_sourceStep {p : Program} {layout : MemoryLayout} {tag : UInt64}
    (blocks : Blocks) (returns capacity sourceFuel : Nat)
    (related : SourceConfig → VeIRCore.Frame → Prop)
    (returned : UInt64 → Silmaril.Machine.BNIL.State → VeIRCore.Frame → Prop)
    (trapped : VeIRCore.Frame → Prop)
    (advance : ∀ src next target,
      sourceStep p layout tag src = .ok (.next next) → related src target →
      next.state.trace.size ≤ capacity →
      ∃ fuel last, Steps blocks returns target fuel last ∧ related next last)
    (finish : ∀ src word state target,
      sourceStep p layout tag src = .ok (.returned word state) → related src target →
      ∃ fuel last, Steps blocks returns target fuel last ∧ returned word state last)
    (semanticTrap : ∀ src msg target,
      sourceStep p layout tag src = .error msg → related src target →
      ∃ fuel last, Steps blocks returns target fuel last ∧ trapped last)
    (overflowTrap : ∀ src next target,
      sourceStep p layout tag src = .ok (.next next) → related src target →
      src.state.trace.size = capacity → next.state.trace.size = capacity + 1 →
      ∃ fuel last, Steps blocks returns target fuel last ∧ trapped last)
    (src : SourceConfig) (target : VeIRCore.Frame) (matched : related src target)
    (before : src.state.trace.size ≤ capacity)
    (nonBudget : sourceRun p layout tag sourceFuel src ≠ .error "instruction budget exhausted") :
    ∃ fuel last, Steps blocks returns target fuel last ∧
      match sourceRun p layout tag sourceFuel src with
      | .ok (word, state) => if state.trace.size ≤ capacity then returned word state last else trapped last
      | .error _ => trapped last := by
  have overflow {last next : SourceConfig} {n : Nat}
      (steps : SourceSteps p layout tag src n last) (full : last.state.trace.size = capacity)
      (append : sourceStep p layout tag last = .ok (.next next)) (excess : next.state.trace.size = capacity + 1) :
      ∃ fuel out, Steps blocks returns target fuel out ∧ trapped out := by
    obtain ⟨_, atAppend, ran, matchedAppend⟩ :=
      veir_follow_sourceSteps blocks returns capacity related advance target steps (by omega) matched
    obtain ⟨_, out, stopped, trapped⟩ := overflowTrap last next atAppend append matchedAppend full excess
    exact ⟨_, out, ran.trans stopped, trapped⟩
  cases run : sourceRun p layout tag sourceFuel src with
  | ok result =>
    obtain ⟨word, state⟩ := result
    by_cases fits : state.trace.size ≤ capacity
    · obtain ⟨_, last, _, steps, done⟩ := veir_sourceRun_return_prefix p layout tag sourceFuel src word state run
      have trace := veir_sourceStep_return_trace p layout tag last word state done
      have lastFits : last.state.trace.size ≤ capacity := by simpa only [trace] using fits
      obtain ⟨_, atReturn, ran, matchedReturn⟩ :=
        veir_follow_sourceSteps blocks returns capacity related advance target steps lastFits matched
      obtain ⟨_, out, ended, value⟩ := finish _ _ _ _ done matchedReturn
      exact ⟨_, out, ran.trans ended, by simpa only [ite_eq_left fits] using value⟩
    · obtain ⟨_, _, _, _, steps, full, append, excess⟩ := veir_sourceRun_overflow_prefix
        p layout tag capacity sourceFuel src word state before (Nat.lt_of_not_ge fits) run
      obtain ⟨_, out, ran, trapped⟩ := overflow steps full append excess
      exact ⟨_, out, ran, by simpa only [ite_eq_right fits] using trapped⟩
  | error msg =>
    have semantic : msg ≠ "instruction budget exhausted" := fun h => nonBudget (h ▸ run)
    obtain ⟨_, last, _, steps, failed⟩ := veir_sourceRun_error_prefix p layout tag sourceFuel src msg semantic run
    by_cases fits : last.state.trace.size ≤ capacity
    · obtain ⟨_, atError, ran, matchedError⟩ :=
        veir_follow_sourceSteps blocks returns capacity related advance target steps fits matched
      obtain ⟨_, out, ended, trapped⟩ := semanticTrap _ _ _ failed matchedError
      exact ⟨_, out, ran.trans ended, trapped⟩
    · obtain ⟨_, _, _, earlier, full, append, excess⟩ := firstOverflow steps before (Nat.lt_of_not_ge fits)
      exact overflow earlier full append excess

private theorem invocation_trace_mono (p : Program) (layout : MemoryLayout) (fuel : Nat)
    (call : Invocation) (state next : Silmaril.Machine.BNIL.State) (word : UInt64)
    (success : run p layout call.tag call.target call.args state fuel = .ok (word, next)) :
    state.trace.size ≤ next.trace.size := by
  rw [veir_run_eq_sourceRun] at success
  by_cases valid : layout.valid = true
  · simp only [valid, ite_true] at success
    obtain ⟨frame, _, evaluated⟩ := veir_except_bind_ok success
    exact veir_sourceRun_trace_mono p layout call.tag fuel ⟨frame, [], state⟩ word next evaluated
  · simp [valid, bind, Except.bind] at success

private theorem invocation_list_trace_mono (p : Program) (layout : MemoryLayout) (fuel : Nat)
    (calls : List Invocation) (partialResult result : RunResult)
    (success : sourceInvocations p layout fuel calls partialResult = .ok result) :
    partialResult.state.trace.size ≤ result.state.trace.size := by
  induction calls generalizing partialResult with
  | nil => cases Except.ok.inj success; exact Nat.le_refl _
  | cons call calls ih =>
    rw [sourceInvocations] at success
    obtain ⟨⟨word, next⟩, invoked, rest⟩ := veir_except_bind_ok success
    exact Nat.le_trans (invocation_trace_mono p layout fuel call partialResult.state next word invoked) (ih _ rest)

/-- The boundary between invocations carries the already written return
    slots, source memory, and the full trace indexed by invocation. -/
structure InvocationsAt (calls : List Invocation) (blocks : Blocks) (setup : VeIR.Output) (layout : MemoryLayout)
    (slots first capacity index : Nat) (remaining : List Invocation) (src : RunResult) (target : VeIRCore.Frame) : Prop where
  position : blocks[if remaining.isEmpty then "finish" else s!"invoke{index}"]? = some target.block
  start : target.index = 0
  count : src.returns.size = index
  fixed : ActivationFixed setup layout slots first capacity target.state
  memory : ActivationMemory layout src.state.memory target.state
  trace : ∃ tagged, tagged.map Prod.snd = src.state.trace ∧ ActivationTrace capacity tagged target.state ∧ IndexedTraceTags calls tagged
  trapClear : backingCell target.state .arena VeIR.trapSlot = some 0
  results : ∀ (i : Nat) (word : UInt64), src.returns[i]? = some word →
    backingCell target.state .arena (VeIR.firstReturnSlot + i) = some word

/-- Entry initialization starts the invocation chain with no source events. -/
theorem InvocationsAt.startEmpty {calls : List Invocation} {blocks : Blocks} {setup : VeIR.Output}
    {layout : MemoryLayout} {slots first capacity : Nat} {target : VeIRCore.Frame}
    (mapped : blocks[if calls.isEmpty then "finish" else "invoke0"]? = some target.block)
    (atStart : target.index = 0) (fixed : ActivationFixed setup layout slots first capacity target.state)
    (memory : ActivationMemory layout {} target.state) (trace : ActivationTrace capacity #[] target.state)
    (flag : backingCell target.state .arena VeIR.trapSlot = some 0) :
    InvocationsAt calls blocks setup layout slots first capacity 0 calls ⟨#[], {}⟩ target := by
  refine ⟨?_, atStart, rfl, fixed, memory, ⟨#[], by simp, trace, indexedTraceTags_empty calls⟩, flag, ?_⟩
  · have zeroName : s!"invoke{(0 : Nat)}" = "invoke0" := by
      apply String.toList_injective
      change ("invoke" ++ toString (0 : Nat)).toList = _
      simp only [String.toList_append, Nat.toString_eq_ofList_toDigits, String.toList_ofList, Nat.toDigits_zero]
      rfl
    simpa only [zeroName] using mapped
  · intro i word found
    simp at found

/-- The successful finish block can read every source result from its reserved slot. -/
theorem InvocationsAt.returnCells {calls : List Invocation} {blocks : Blocks} {setup : VeIR.Output}
    {layout : MemoryLayout} {slots first capacity : Nat} {src : RunResult} {target : VeIRCore.Frame}
    (matched : InvocationsAt calls blocks setup layout slots first capacity calls.length [] src target) :
    ∀ i < calls.length, backingCell target.state .arena (VeIR.firstReturnSlot + i) = src.returns[i]? := by
  intro i bound
  have valid : i < src.returns.size := by simpa only [matched.count] using bound
  rw [Array.getElem?_eq_getElem valid]
  exact matched.results i src.returns[i] (Array.getElem?_eq_getElem valid)

/-- Expose the invocation indices in the same order as the source events. -/
theorem InvocationsAt.traceIndices {calls : List Invocation} {blocks : Blocks} {setup : VeIR.Output}
    {layout : MemoryLayout} {slots first capacity index : Nat} {remaining : List Invocation}
    {src : RunResult} {target : VeIRCore.Frame}
    (matched : InvocationsAt calls blocks setup layout slots first capacity index remaining src target) :
    ∃ indices : Array Nat, indices.size = src.state.trace.size ∧
      ∀ (k i : Nat) (event : MemEvent), indices[k]? = some i → src.state.trace[k]? = some event →
        IndexedEventTag calls i event := by
  obtain ⟨trace, source, _, tags⟩ := matched.trace
  refine ⟨trace.map Prod.fst, by rw [← source, Array.size_map, Array.size_map], ?_⟩
  intro k i event atIndex atEvent
  exact tags.resolve atIndex (by simpa only [source] using atEvent)

private theorem InvocationsAt.traceFits {calls : List Invocation} {blocks : Blocks} {setup : VeIR.Output} {layout : MemoryLayout}
    {slots first capacity index : Nat} {remaining : List Invocation} {src : RunResult} {target : VeIRCore.Frame}
    (matched : InvocationsAt calls blocks setup layout slots first capacity index remaining src target) :
    src.state.trace.size ≤ capacity := by
  obtain ⟨tagged, same, fits, _⟩ := matched.trace
  rw [← same, Array.size_map]
  exact fits.1

/-- Compose the invocation blocks through the shared arena. The per-call
    premise starts at the actual `invoke` boundary and includes activation
    entry and return. It is also used for semantic errors and trace overflow. -/
private theorem invocationSuffixSteps {p : Program} {layout : MemoryLayout} {setup : VeIR.Output}
    (blocks : Blocks) (returnCount slots first capacity sourceFuel : Nat) (calls : List Invocation)
    (callSteps : ∀ index call remaining partialResult start,
      calls.drop index = call :: remaining →
      InvocationsAt calls blocks setup layout slots first capacity index (call :: remaining) partialResult start →
      run p layout call.tag call.target call.args partialResult.state sourceFuel ≠ .error "instruction budget exhausted" →
      ∃ fuel after, Steps blocks returnCount start fuel after ∧
        match run p layout call.tag call.target call.args partialResult.state sourceFuel with
        | .ok (word, state) => if state.trace.size ≤ capacity then
            InvocationsAt calls blocks setup layout slots first capacity (index + 1) remaining
              ⟨partialResult.returns.push word, state⟩ after
          else ActivationTrap blocks setup layout slots first capacity after
        | .error _ => ActivationTrap blocks setup layout slots first capacity after)
    (index : Nat) (remaining : List Invocation) (partialResult : RunResult) (target : VeIRCore.Frame)
    (suffix : calls.drop index = remaining)
    (matched : InvocationsAt calls blocks setup layout slots first capacity index remaining partialResult target)
    (nonBudget : sourceInvocations p layout sourceFuel remaining partialResult ≠ .error "instruction budget exhausted") :
    ∃ fuel last, Steps blocks returnCount target fuel last ∧
      match sourceInvocations p layout sourceFuel remaining partialResult with
      | .ok result => if result.state.trace.size ≤ capacity then
          InvocationsAt calls blocks setup layout slots first capacity (index + remaining.length) [] result last
        else ActivationTrap blocks setup layout slots first capacity last
      | .error _ => ActivationTrap blocks setup layout slots first capacity last := by
  induction remaining generalizing index partialResult target with
  | nil =>
    refine ⟨0, target, .refl _, ?_⟩
    simpa only [sourceInvocations, ite_eq_left matched.traceFits, List.length_nil, Nat.add_zero] using matched
  | cons call remaining ih =>
    cases active : run p layout call.tag call.target call.args partialResult.state sourceFuel with
    | error msg =>
      have sem : msg ≠ "instruction budget exhausted" := by
        intro same
        apply nonBudget
        rw [sourceInvocations, active, same]
        rfl
      obtain ⟨fuel, out, steps, failed⟩ := callSteps index call remaining partialResult target suffix matched
        (fun h => sem (Except.error.inj (active.symm.trans h)))
      rw [sourceInvocations, active]
      rw [active] at failed
      exact ⟨fuel, out, steps, failed⟩
    | ok value =>
      obtain ⟨word, state⟩ := value
      let next : RunResult := ⟨partialResult.returns.push word, state⟩
      have continued : sourceInvocations p layout sourceFuel (call :: remaining) partialResult =
          sourceInvocations p layout sourceFuel remaining next := by
        rw [sourceInvocations, active]
        rfl
      obtain ⟨fuel, out, steps, outcome⟩ := callSteps index call remaining partialResult target suffix matched
        (fun h => by rw [active] at h; cases h)
      rw [active] at outcome
      rw [continued]
      by_cases fits : state.trace.size ≤ capacity
      · have boundary : InvocationsAt calls blocks setup layout slots first capacity (index + 1) remaining next out :=
          by simpa only [ite_eq_left fits] using outcome
        have tailSuffix : calls.drop (index + 1) = remaining := by
          simp only [← List.drop_drop, suffix, List.drop_succ_cons, List.drop_zero]
        obtain ⟨_, last, tail, result⟩ := ih (index + 1) next out tailSuffix boundary (continued ▸ nonBudget)
        exact ⟨_, last, steps.trans tail, by simpa only [List.length_cons, Nat.add_right_comm, Nat.add_assoc] using result⟩
      · have trapped : ActivationTrap blocks setup layout slots first capacity out := by simpa only [ite_eq_right fits] using outcome
        refine ⟨fuel, out, steps, ?_⟩
        cases tail : sourceInvocations p layout sourceFuel remaining next with
        | error _ => exact trapped
        | ok result =>
          have grew := invocation_list_trace_mono p layout sourceFuel remaining next result tail
          change state.trace.size ≤ result.state.trace.size at grew
          have full : ¬ result.state.trace.size ≤ capacity := by omega
          simpa only [ite_eq_right full] using trapped

/-- Chain the compiled invocation boundaries for `runInvocations`. Each
    supplied per-call simulation covers one invocation with a fresh source
    instruction budget and carries its final memory and trace to the next. -/
theorem veir_invocations_steps {p : Program} {layout : MemoryLayout} {setup : VeIR.Output}
    (blocks : Blocks) (returnCount slots first capacity sourceFuel : Nat) (calls : List Invocation)
    (callSteps : ∀ index call remaining partialResult start,
      calls.drop index = call :: remaining →
      InvocationsAt calls blocks setup layout slots first capacity index (call :: remaining) partialResult start →
      run p layout call.tag call.target call.args partialResult.state sourceFuel ≠ .error "instruction budget exhausted" →
      ∃ fuel after, Steps blocks returnCount start fuel after ∧
        match run p layout call.tag call.target call.args partialResult.state sourceFuel with
        | .ok (word, state) => if state.trace.size ≤ capacity then
            InvocationsAt calls blocks setup layout slots first capacity (index + 1) remaining
              ⟨partialResult.returns.push word, state⟩ after
          else ActivationTrap blocks setup layout slots first capacity after
        | .error _ => ActivationTrap blocks setup layout slots first capacity after)
    (initial : Silmaril.Machine.BNIL.State) (target : VeIRCore.Frame)
    (valid : layout.valid = true)
    (matched : InvocationsAt calls blocks setup layout slots first capacity 0 calls ⟨#[], initial⟩ target)
    (nonBudget : runInvocations p layout calls initial sourceFuel ≠ .error "instruction budget exhausted") :
    ∃ fuel last, Steps blocks returnCount target fuel last ∧
      match runInvocations p layout calls initial sourceFuel with
      | .ok result => if result.state.trace.size ≤ capacity then
          InvocationsAt calls blocks setup layout slots first capacity calls.length [] result last
        else ActivationTrap blocks setup layout slots first capacity last
      | .error _ => ActivationTrap blocks setup layout slots first capacity last := by
  have source : runInvocations p layout calls initial sourceFuel =
      sourceInvocations p layout sourceFuel calls ⟨#[], initial⟩ := by
    rw [veir_runInvocations_eq_sourceInvocations]
    simp only [valid, ite_true]
  rw [source] at nonBudget ⊢
  obtain ⟨fuel, last, ran, outcome⟩ := invocationSuffixSteps blocks returnCount slots first capacity sourceFuel
    calls callSteps 0 calls ⟨#[], initial⟩ target List.drop_zero matched nonBudget
  refine ⟨fuel, last, ran, ?_⟩
  cases evaluated : sourceInvocations p layout sourceFuel calls ⟨#[], initial⟩ <;>
    rw [evaluated] at outcome <;> simpa only [Nat.zero_add] using outcome

end Silmaril.Proofs.Machine.BNIL.VeIRSound
