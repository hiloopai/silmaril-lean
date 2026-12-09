module

public import Silmaril.Proofs.Machine.BNIL.VeIRRuntimeNormalize
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeBuilder
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeNormalize
import all Silmaril.Proofs.Machine.BNIL.VeIRBuilder
import all Silmaril.Proofs.Machine.BNIL.VeIRCFG

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

/-- Instructions appended at the open entry cursor. Literals are hoisted and
    leave this cursor and its instruction list unchanged. -/
structure EntryAppends (s t : VeIR.Output) (instructions : List Instruction) : Prop where
  point : t.point = s.point
  block : ∀ b, s.blocks[s.point]? = some b →
    t.blocks[t.point]? = some { b with body := b.body ++ instructions.toArray }

private theorem EntryAppends.refl (s : VeIR.Output) : EntryAppends s s [] := by
  exact ⟨rfl, fun _ h => by simpa using h⟩

private theorem EntryAppends.trans {s t u : VeIR.Output} {xs ys : List Instruction}
    (left : EntryAppends s t xs) (right : EntryAppends t u ys) : EntryAppends s u (xs ++ ys) := by
  refine ⟨right.point.trans left.point, fun b h => ?_⟩
  have join : xs.toArray ++ ys.toArray = (xs ++ ys).toArray := by
    apply Array.ext'
    simp
  simpa only [Array.append_assoc, join] using right.block _ (left.block b h)

private theorem entryAppend (s t : VeIR.Output) (i : Instruction)
    (run : (VeIR.addInstruction i).run s = .ok ((), t)) : EntryAppends s t [i] := by
  cases Except.ok.inj run
  exact ⟨rfl, fun b h => by simp [Array.getElem?_modify, h]⟩

private theorem entryLiteral (s t : VeIR.Output) (w : Nat) (word : UInt64) (r : Ref)
    (run : (VeIR.constant word w).run s = .ok (r, t)) : EntryAppends s t [] := by
  have ⟨hb, hp⟩ := veir_constant_blocks _ _ _ _ _ run
  refine ⟨hp, ?_⟩
  intro b h
  simpa [hb, hp] using h

private theorem entryTemporary (s t : VeIR.Output) (op : Op) (r : Ref)
    (run : (VeIR.inst op).run s = .ok (r, t)) : EntryAppends s t [.bind r.name op] := by
  rw [veir_inst] at run
  cases Except.ok.inj run
  exact ⟨rfl, fun b h => by simp [Array.getElem?_modify, h]⟩

private theorem entryGepOp (s t : VeIR.Output) (base : Ref) (elem : Element) (i : Nat) (op : Op)
    (run : (VeIR.gepOp base elem i).run s = .ok (op, t)) :
    ∃ index : Option Ref, EntryAppends s t [] ∧ op =
      (match index with | none => .gepConst elem base i | some ref => .gepDyn elem base ref) ∧
      match index with
      | none => i < 2^31
      | some r => t.constants[(64, i.toUInt64)]? = some r := by
  unfold VeIR.gepOp at run
  split at run
  · rename_i small
    cases Except.ok.inj run
    exact ⟨none, EntryAppends.refl _, rfl, small⟩
  · rw [StateT.run_bind] at run
    obtain ⟨⟨r, mid⟩, allocated, rest⟩ := veir_except_bind_ok run
    cases Except.ok.inj rest
    exact ⟨some r, entryLiteral _ _ _ _ _ allocated, rfl, constant_cached_of_run _ _ w64 _ _ allocated⟩

def entryNamedGep (name base : String) (elem : Element) (i : Nat) : VeIR.Emit Unit := do
  VeIR.bindNamed name (← VeIR.gepOp (VeIR.ptrRef base) elem i)

private theorem entryNamedGep_run (s t : VeIR.Output) (name base : String) (buffer : Buffer)
    (elem : Element) (i : Nat) (run : (entryNamedGep name base elem i).run s = .ok ((), t)) :
    ∃ index : Option Ref,
      EntryAppends s t [(EntryAction.pointer name base buffer elem i index).instruction] ∧
      match index with
      | none => i < 2^31
      | some ref => t.constants[(64, i.toUInt64)]? = some ref := by
  unfold entryNamedGep at run
  rw [StateT.run_bind] at run
  obtain ⟨⟨op, mid⟩, gep, binding⟩ := veir_except_bind_ok run
  obtain ⟨index, unchanged, rfl, typed⟩ := entryGepOp _ _ _ _ _ _ gep
  have added := entryAppend mid t _ binding
  refine ⟨index, ?_, ?_⟩
  · cases index <;> exact unchanged.trans added
  · cases index with
    | none => exact typed
    | some r => exact (effectApplied binding (effectAdd _)).cache _ _ typed

def entryNamedGepStep (names : Nat → String) (base : String) (elem : Element)
    (i : Nat) (_ : PUnit) : VeIR.Emit (ForInStep PUnit) := do
  VeIR.bindNamed (names i) (← VeIR.gepOp (VeIR.ptrRef base) elem i)
  return .yield PUnit.unit

/-- The contiguous arena and local-initialization ranges emit an ascending
    pointer binding for each requested slot. The GEP form and its literal
    operand come from the actual builder run. -/
theorem veir_entry_named_geps (names : Nat → String) (base : String) (buffer : Buffer) (elem : Element)
    (indices : List Nat) (s t : VeIR.Output)
    (run : (forIn indices PUnit.unit (entryNamedGepStep names base elem)).run s = .ok (PUnit.unit, t)) :
    ∃ offsets : List (Nat × Option Ref), offsets.map Prod.fst = indices ∧
      EntryAppends s t (offsets.map fun (i, offset) => (EntryAction.pointer (names i) base buffer elem i offset).instruction) ∧
      ∀ item ∈ offsets, match item.2 with
      | none => item.1 < 2^31
      | some r => t.constants[(64, item.1.toUInt64)]? = some r := by
  induction indices generalizing s with
  | nil =>
    cases Except.ok.inj run
    exact ⟨[], rfl, EntryAppends.refl _, by simp⟩
  | cons i rest ih =>
    rw [List.forIn_cons, StateT.run_bind] at run
    obtain ⟨⟨step, nextState⟩, head, tail⟩ := veir_except_bind_ok run
    have head' : (entryNamedGep (names i) base elem i >>= fun _ => pure (ForInStep.yield PUnit.unit)).run s = .ok (step, nextState) := by
      simpa only [entryNamedGep, entryNamedGepStep, bind_assoc] using head
    clear head
    rw [StateT.run_bind] at head'
    obtain ⟨⟨_, next⟩, gep, done⟩ := veir_except_bind_ok head'
    cases Except.ok.inj done
    obtain ⟨offset, appends, fact⟩ := entryNamedGep_run _ _ _ _ buffer _ _ gep
    obtain ⟨offsets, eq, appended, facts⟩ := ih next tail
    have ext : BuilderEffect (forIn rest PUnit.unit (entryNamedGepStep names base elem)) := by
      refine effectForIn _ _ _ ?_
      intro _ _ _
      unfold entryNamedGepStep
      refine effectBind ?_ fun _ => effectBind (effectAdd _) fun _ => effectPure _
      unfold VeIR.gepOp
      split
      · exact effectPure _
      · exact effectBind (effectLit _) fun _ => effectPure _
    refine ⟨(i, offset) :: offsets, congrArg (i :: ·) eq, appends.trans appended, ?_⟩
    intro item mem
    rcases List.mem_cons.mp mem with same | later
    · cases same
      cases offset with
      | none => exact fact
      | some r => exact (effectApplied tail ext).cache _ _ fact
    · exact facts _ later

def entryZeroWord (zero : Ref) (i : Nat) (_ : PUnit) : VeIR.Emit (ForInStep PUnit) := do
  VeIR.store zero (VeIR.ptrRef s!"%slot{i}")
  return .yield PUnit.unit

/-- The zeroing suffix of the header contains one word store for every arena
    slot, in exactly the order used by the existing arena-zeroing proof. -/
theorem veir_entry_zero_word_suffix (zero : Ref) (slots : Nat) (s t : VeIR.Output)
    (run : (forIn ([:slots] : Std.Legacy.Range) PUnit.unit (entryZeroWord zero)).run s = .ok (PUnit.unit, t)) :
    EntryAppends s t ((List.range slots).map fun i => .store .i64 zero (VeIR.ptrRef s!"%slot{i}")) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at run
  change (forIn (List.range' 0 ((slots - 0 + 1 - 1) / 1) 1) PUnit.unit (entryZeroWord zero)).run s = _ at run
  simp only [Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, ← List.range_eq_range'] at run
  generalize List.range slots = indices at run ⊢
  induction indices generalizing s with
  | nil =>
    cases Except.ok.inj run
    exact EntryAppends.refl _
  | cons i rest ih =>
    rw [List.forIn_cons, StateT.run_bind] at run
    obtain ⟨⟨step, nextState⟩, head, tail⟩ := veir_except_bind_ok run
    unfold entryZeroWord at head
    rw [StateT.run_bind] at head
    obtain ⟨⟨_, next⟩, store, done⟩ := veir_except_bind_ok head
    cases Except.ok.inj done
    exact (entryAppend _ _ _ store).trans (ih next tail)

/-- The two instructions initializing a byte use the pointer that `gep`
    just produced, even when its offset requires a hoisted i64 literal. -/
def entryZeroByte (base : String) (i : Nat) (zero : Ref) : VeIR.Emit Unit := do
  VeIR.store zero (← VeIR.gep (VeIR.ptrRef base) .i8 i) .i8

theorem veir_entry_zero_byte (s t : VeIR.Output) (base : String) (b : Buffer) (i : Nat) (zero : Ref)
    (run : (entryZeroByte base i zero).run s = .ok ((), t)) :
    ∃ (name : String) (offset : Option Ref),
      EntryAppends s t [(EntryAction.pointer name base b .i8 i offset).instruction,
        (EntryAction.zeroByte name b i zero).instruction] ∧
      (∃ n : Nat, name = s!"%v{n}") ∧
      match offset with
      | none => i < 2^31
      | some ref => t.constants[(64, i.toUInt64)]? = some ref := by
  unfold entryZeroByte VeIR.gep at run
  simp only [bind_assoc] at run
  rw [StateT.run_bind] at run
  obtain ⟨⟨op, mid⟩, gep, run⟩ := veir_except_bind_ok run
  rw [StateT.run_bind] at run
  obtain ⟨⟨ptr, afterPtr⟩, made, stored⟩ := veir_except_bind_ok run
  obtain ⟨offset, first, opEq, fact⟩ := entryGepOp _ _ _ _ _ _ gep
  have second := entryTemporary _ _ _ _ made
  have form : ∃ n : Nat, ptr.name = s!"%v{n}" := by
    rw [veir_inst] at made
    cases Except.ok.inj made
    exact ⟨_, rfl⟩
  have typed : ptr.ty = .ptr := by
    rw [veir_inst] at made
    cases Except.ok.inj made
    rw [opEq]
    cases offset <;> rfl
  have ptrEq : ptr = VeIR.ptrRef ptr.name := by cases ptr; cases typed; rfl
  have store : (VeIR.store zero (VeIR.ptrRef ptr.name) .i8).run afterPtr = .ok ((), t) := by
    simpa only [← ptrEq] using stored
  have third := entryAppend _ _ _ store
  refine ⟨ptr.name, offset, ?_, form, ?_⟩
  · rw [opEq] at second
    cases offset <;> exact (first.trans second).trans third
  · cases offset with
    | none => exact fact
    | some r => exact ((effectApplied made (effectInst _)).trans
        (effectApplied store (effectStoreWord _ _ _))).cache _ _ fact

private theorem entryZeroByteEffect (base : String) (i : Nat) (zero : Ref) : BuilderEffect (entryZeroByte base i zero) := by
  unfold entryZeroByte
  refine effectBind ?_ fun _ => effectStoreWord _ _ _
  unfold VeIR.gep
  refine effectBind ?_ effectInst
  unfold VeIR.gepOp
  split
  · exact effectPure _
  · exact effectBind (effectLit _) fun _ => effectPure _

/-- Each byte in a region and its corresponding flat flag are cleared in
    adjacent pairs of pointer bindings and stores. -/
def entryRegionByteStep (region offset : Nat) (zero : Ref) (i : Nat) (_ : PUnit) : VeIR.Emit (ForInStep PUnit) := do
  entryZeroByte s!"%r{region}" i zero
  entryZeroByte "%byte_init" (offset + i) zero
  return .yield PUnit.unit

/-- An annotated pair of byte clears from the actual region initialization
    loop. `offset` is the cumulative size of the preceding regions. -/
structure EntryRegionByteCode (region offset i : Nat) (zero : Ref) where
  dataName : String
  initName : String
  dataOffset : Option Ref
  initOffset : Option Ref

def EntryRegionByteCode.actions {region offset i : Nat} {zero : Ref}
    (c : EntryRegionByteCode region offset i zero) : List EntryAction :=
  [.pointer c.dataName s!"%r{region}" (.region region) .i8 i c.dataOffset,
    .zeroByte c.dataName (.region region) i zero,
    .pointer c.initName "%byte_init" .byteInit .i8 (offset + i) c.initOffset,
    .zeroByte c.initName .byteInit (offset + i) zero]

def EntryGepLiteral (s : VeIR.Output) (i : Nat) : Option Ref → Prop
  | none => i < 2^31
  | some r => s.constants[(64, i.toUInt64)]? = some r

private theorem EntryGepLiteral.keep {s t : VeIR.Output} {i : Nat} {r : Option Ref}
    (e : RuntimeBuilderExtends s t) (h : EntryGepLiteral s i r) : EntryGepLiteral t i r := by
  cases r with
  | none => exact h
  | some ref => exact e.cache _ _ h

private theorem entryRegionByteStepEffect (region offset : Nat) (zero : Ref) (i : Nat) (u : Unit) :
    BuilderEffect (entryRegionByteStep region offset zero i u) :=
  effectBind (entryZeroByteEffect _ _ _) fun _ => effectBind (entryZeroByteEffect _ _ _) fun _ => effectPure _

theorem veir_entry_region_byte_loop (region offset : Nat) (zero : Ref) (indices : List Nat) (s t : VeIR.Output)
    (run : (forIn indices PUnit.unit (entryRegionByteStep region offset zero)).run s = .ok ((), t)) :
    ∃ emitted : List ((i : Nat) × EntryRegionByteCode region offset i zero),
      emitted.map Sigma.fst = indices ∧
      EntryAppends s t (emitted.flatMap fun byte => byte.2.actions.map EntryAction.instruction) ∧
      ∀ byte ∈ emitted, EntryGepLiteral t byte.1 byte.2.dataOffset ∧ EntryGepLiteral t (offset + byte.1) byte.2.initOffset := by
  induction indices generalizing s with
  | nil =>
    cases Except.ok.inj run
    exact ⟨[], rfl, EntryAppends.refl _, by simp⟩
  | cons i rest ih =>
    rw [List.forIn_cons, StateT.run_bind] at run
    obtain ⟨⟨_, _⟩, head, tail⟩ := veir_except_bind_ok run
    unfold entryRegionByteStep at head
    rw [StateT.run_bind] at head
    obtain ⟨⟨_, mid⟩, data, head⟩ := veir_except_bind_ok head
    rw [StateT.run_bind] at head
    obtain ⟨⟨_, next⟩, init, head⟩ := veir_except_bind_ok head
    cases Except.ok.inj head
    obtain ⟨dataName, dataOffset, dataAt, _, dataLiteral⟩ := veir_entry_zero_byte _ _ _ (.region region) _ _ data
    obtain ⟨initName, initOffset, initAt, _, initLiteral⟩ := veir_entry_zero_byte _ _ _ .byteInit _ _ init
    obtain ⟨emitted, same, appended, kept⟩ := ih next tail
    let byte : EntryRegionByteCode region offset i zero := ⟨dataName, initName, dataOffset, initOffset⟩
    refine ⟨⟨i, byte⟩ :: emitted, congrArg (i :: ·) same, (dataAt.trans initAt).trans appended, ?_⟩
    have afterInit := effectApplied init (entryZeroByteEffect _ _ _)
    have afterRest := effectApplied tail (effectForIn _ _ _ fun item _ u => entryRegionByteStepEffect _ _ _ item u)
    intro item h
    rcases List.mem_cons.mp h with eq | later
    · subst item
      exact ⟨EntryGepLiteral.keep (afterInit.trans afterRest) dataLiteral, EntryGepLiteral.keep afterRest initLiteral⟩
    · exact kept _ later

/-- The entry code that allocates one region and clears its backing bytes
    and the corresponding flags. The builder's accumulator is the flat offset. -/
def entryRegionStep (zero : Ref) (placement : MemRegion × Nat) (offset : Nat) : VeIR.Emit (ForInStep Nat) := do
  let (region, i) := placement
  let len ← VeIR.lit region.size
  VeIR.bindNamed s!"%r{i}" (.alloca (.region i) .i8 len)
  for off in [:region.size] do
    entryZeroByte s!"%r{i}" off zero
    entryZeroByte "%byte_init" (offset + off) zero
  return .yield (offset + region.size)

/-- A region's allocation and its byte clears taken from `entryRegionStep`,
    with a backing-store clear and a flat flag clear at every offset. -/
theorem veir_entry_region_step (region : MemRegion) (i offset : Nat) (zero : Ref) (s t : VeIR.Output)
    (result : ForInStep Nat) (run : (entryRegionStep zero (region, i) offset).run s = .ok (result, t)) :
    ∃ (len : Ref) (emitted : List ((off : Nat) × EntryRegionByteCode i offset off zero)),
      result = .yield (offset + region.size) ∧ emitted.map Sigma.fst = List.range region.size ∧
      EntryAppends s t ((EntryAction.allocate s!"%r{i}" (.region i) .i8 len region.size).instruction ::
        emitted.flatMap fun byte => byte.2.actions.map EntryAction.instruction) ∧
      t.constants[(64, region.size.toUInt64)]? = some len ∧
      ∀ byte ∈ emitted, EntryGepLiteral t byte.1 byte.2.dataOffset ∧ EntryGepLiteral t (offset + byte.1) byte.2.initOffset := by
  unfold entryRegionStep at run
  rw [StateT.run_bind] at run
  obtain ⟨⟨len, afterLen⟩, literal, run⟩ := veir_except_bind_ok run
  rw [StateT.run_bind] at run
  obtain ⟨⟨_, afterAlloc⟩, allocation, run⟩ := veir_except_bind_ok run
  rw [StateT.run_bind] at run
  obtain ⟨⟨clearedUnit, afterClear⟩, cleared, run⟩ := veir_except_bind_ok run
  cases Except.ok.inj run
  have unchanged := entryLiteral _ _ _ _ _ literal
  have appended := entryAppend _ _ _ allocation
  have lenCached := (effectApplied allocation (effectAdd _)).cache _ _
    (constant_cached_of_run _ _ w64 _ _ literal)
  cases clearedUnit
  change (forIn ([:region.size] : Std.Legacy.Range) PUnit.unit (entryRegionByteStep i offset zero)).run afterAlloc = _ at cleared
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at cleared
  change (forIn (List.range' 0 ((region.size - 0 + 1 - 1) / 1) 1) PUnit.unit (entryRegionByteStep i offset zero)).run afterAlloc = _ at cleared
  simp only [Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, ← List.range_eq_range'] at cleared
  obtain ⟨list, covers, bytes, refs⟩ := veir_entry_region_byte_loop i offset zero _ _ _ cleared
  have keeps := effectApplied cleared (effectForIn _ _ _ fun j _ u => entryRegionByteStepEffect _ _ _ j u)
  exact ⟨len, list, rfl, covers, (unchanged.trans appended).trans bytes, keeps.cache _ _ lenCached, refs⟩

/-- Region allocation and byte-store annotations in header traversal order. -/
structure EntryRegionCode (zero : Ref) where
  region : MemRegion
  index : Nat
  flat : Nat
  len : Ref
  bytes : List ((off : Nat) × EntryRegionByteCode index flat off zero)

def EntryRegionCode.actions {zero : Ref} (c : EntryRegionCode zero) : List EntryAction :=
  .allocate s!"%r{c.index}" (.region c.index) .i8 c.len c.region.size :: c.bytes.flatMap fun b => b.2.actions

private theorem entryRegionStepEffect (zero : Ref) (row : MemRegion × Nat) (offset : Nat) :
    BuilderEffect (entryRegionStep zero row offset) := by
  rcases row with ⟨r, i⟩
  unfold entryRegionStep
  refine effectBind (effectLit _) fun _ => effectBind (effectAdd _) fun _ => ?_
  exact effectBind (effectRange _ _ _ fun off u => entryRegionByteStepEffect i offset zero off u) fun _ => effectPure _

/-- Enumerate all allocations and byte clears in the emitted region prefix,
    preserving the cumulative flat offset and each hoisted operand. -/
theorem veir_entry_regions (zero : Ref) (rows : List (MemRegion × Nat)) (offset final : Nat)
    (s t : VeIR.Output) (run : (forIn rows offset (entryRegionStep zero)).run s = .ok (final, t)) :
    ∃ emitted : List (EntryRegionCode zero),
      emitted.map (fun c => (c.region, c.index)) = rows ∧
      emitted.map (·.flat) = (rows.scanl (fun n row => n + row.1.size) offset).dropLast ∧
      EntryAppends s t ((emitted.flatMap EntryRegionCode.actions).map EntryAction.instruction) ∧
      ∀ c ∈ emitted, c.bytes.map Sigma.fst = List.range c.region.size ∧
        t.constants[(64, c.region.size.toUInt64)]? = some c.len ∧
        ∀ byte ∈ c.bytes, EntryGepLiteral t byte.1 byte.2.dataOffset ∧
          EntryGepLiteral t (c.flat + byte.1) byte.2.initOffset := by
  induction rows generalizing offset s with
  | nil =>
    cases Except.ok.inj run
    exact ⟨[], rfl, by simp, EntryAppends.refl _, by simp⟩
  | cons row remaining ih =>
    rcases row with ⟨r, i⟩
    rw [List.forIn_cons, StateT.run_bind] at run
    obtain ⟨⟨step, mid⟩, head, tail⟩ := veir_except_bind_ok run
    obtain ⟨len, bytes, rfl, covers, code, count, flags⟩ := veir_entry_region_step r i offset zero _ _ _ head
    obtain ⟨emitted, regions, flats, later, info⟩ := ih _ mid tail
    let region : EntryRegionCode zero := ⟨r, i, offset, len, bytes⟩
    have ext := effectApplied tail (effectForIn _ _ _ fun row _ o => entryRegionStepEffect zero row o)
    refine ⟨region :: emitted, congrArg ((r,i) :: ·) regions, ?_, ?_, ?_⟩
    · simpa [List.scanl_cons, List.dropLast_cons_of_ne_nil (by simp : remaining.scanl (fun n row => n + row.1.size) (offset + r.size) ≠ []),
        region] using congrArg (offset :: ·) flats
    · simpa only [List.flatMap_cons, List.map_append, region, EntryRegionCode.actions, List.map_cons, List.map_flatMap] using
        code.trans later
    · intro c h
      rcases List.mem_cons.mp h with eq | member
      · subst c
        exact ⟨covers, ext.cache _ _ count, fun byte found =>
          ⟨EntryGepLiteral.keep ext (flags byte found).1, EntryGepLiteral.keep ext (flags byte found).2⟩⟩
      · exact info _ member

end Silmaril.Proofs.Machine.BNIL.VeIRSound
