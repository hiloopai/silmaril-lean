module

public import Silmaril.Proofs.Machine.BNIL.VeIRRuntimeRegions
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeBase
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeRegions
import all Silmaril.Proofs.Machine.BNIL.VeIRWords

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

/-- Transfer both i64 operands before binding the `byteLoop` arguments.
    The same transfer serves loop entry and the load and store back edges. -/
private theorem transferLoop (blocks : Blocks) (dest : VeIRCore.Block) (st : VeIRCore.State)
    (indexRef accumRef : Ref) (index accum : UInt64)
    (found : blocks["byteLoop"]? = some dest)
    (args : dest.args = [VeIR.intRef "%index", VeIR.intRef "%accum"])
    (readIndex : st.integer w64 indexRef = .ok index) (readAccum : st.integer w64 accumRef = .ok accum) :
    transfer blocks st ⟨"byteLoop", [indexRef, accumRef]⟩ =
      .ok ⟨dest, 0, writeInt (writeInt st "%index" w64 index) "%accum" w64 accum⟩ := by
  simp only [transfer, found, args, List.mapM_cons, List.mapM_nil,
    runtime_lookup_integer st w64 _ _ readIndex, runtime_lookup_integer st w64 _ _ readAccum,
    bind, Except.bind, pure, Except.pure]
  rfl

/-- The real `accessStart` terminator initializes both loop arguments and
    leaves all other SSA values, including the resolved pointers, intact. -/
theorem veir_access_start_steps (blocks : Blocks) (arity : Nat) (st : VeIRCore.State)
    (zero : Ref) (dest : VeIRCore.Block) (found : blocks["byteLoop"]? = some dest)
    (args : dest.args = [VeIR.intRef "%index", VeIR.intRef "%accum"])
    (read : st.integer w64 zero = .ok 0) :
    let start : VeIRCore.Block := ⟨"accessStart", [VeIR.ptrRef "%resolved", VeIR.ptrRef "%resolvedInit"],
      #[], .br ⟨"byteLoop", [zero, zero]⟩⟩
    ∃ next, Steps blocks arity ⟨start, 0, st⟩ 1 ⟨dest, 0, next⟩ ∧
      next.integer w64 (VeIR.intRef "%index") = .ok 0 ∧ next.integer w64 (VeIR.intRef "%accum") = .ok 0 ∧
      next.memory = st.memory ∧
      ∀ name, name ≠ "%index" → name ≠ "%accum" → next.values[name]? = st.values[name]? := by
  let mid := writeInt st "%index" w64 0
  let next := writeInt mid "%accum" w64 0
  have transfer := transferLoop blocks dest st zero zero 0 0 found args read read
  have index : mid.integer w64 (VeIR.intRef "%index") = .ok 0 := integer_insert st w64 (VeIR.intRef "%index") 0 rfl
  refine ⟨next, .next ?_ (.refl _), (integer_insert_other mid "%accum" (.int w64 0) w64
    (VeIR.intRef "%index") (by decide)).trans index, integer_insert mid w64 (VeIR.intRef "%accum") 0 rfl, rfl, ?_⟩
  · simp only [step, Array.getElem?_empty, transfer, bind, Except.bind, pure, Except.pure]
    rfl
  · intro name ni na
    simp [next, mid, Std.HashMap.getElem?_insert, Ne.symm ni, Ne.symm na]

/-- The actual `byteLoop` comparison uses unsigned i64 indices. The loop
    takes the byte path precisely for `i < width` and otherwise reaches `event`. -/
theorem veir_byteLoop_guard_steps (blocks : Blocks) (arity : Nat) (st : VeIRCore.State)
    (testName : String) (i width : Nat) (dest : VeIRCore.Block)
    (indexBound : i < 2^64) (widthBound : width < 2^64)
    (readIndex : st.integer w64 (VeIR.intRef "%index") = .ok i.toUInt64)
    (readWidth : st.integer w64 widthRef = .ok width.toUInt64)
    (found : blocks[if i < width then "byteStep" else "event"]? = some dest) (args : dest.args = []) :
    let loop : VeIRCore.Block := ⟨"byteLoop", [VeIR.intRef "%index", VeIR.intRef "%accum"],
      #[.bind testName (.icmp .ult w64 (VeIR.intRef "%index") widthRef)],
      .condBr (VeIR.intRef testName w1) ⟨"byteStep", []⟩ ⟨"event", []⟩⟩
    ∃ next, Steps blocks arity ⟨loop, 0, st⟩ 2 ⟨dest, 0, next⟩ ∧ next.memory = st.memory ∧
      ∀ name, testName ≠ name → next.values[name]? = st.values[name]? := by
  have h : i.toUInt64 < width.toUInt64 ↔ i < width := by
    rw [UInt64.lt_iff_toNat_lt, veir_toNat_of_lt indexBound, veir_toNat_of_lt widthBound]
  let next := writeInt st testName w1 (truth (i.toUInt64 < width.toUInt64))
  exact ⟨next, veir_runtime_ult_steps blocks arity _ dest st 0 _ _ _ _ _ _ _ readIndex readWidth
    rfl rfl rfl (by simpa only [h] using found) args, rfl, fun name safe => by
      simp [next, Std.HashMap.getElem?_insert, safe]⟩

/-- The `byteStep` subtraction, endian select and left shift compute the
    source byte shift. The computed amount is also a safe LLVM shift count
    for the following load or store instruction. -/
theorem veir_byteStep_shift (endian : Endian) (width i : Nat) (bound : width ≤ 8) (inside : i < width) :
    let opposite := width.toUInt64 - 1 - i.toUInt64
    let endianIndex := match endian with | .little => i.toUInt64 | .big => opposite
    evalBin .shl w64 endianIndex 3 = .ok (byteShift endian width i).toUInt64 ∧
      (byteShift endian width i).toUInt64.toNat < w64.bits := by
  have wFits : width < 2^64 := by omega
  have iFits : i < 2^64 := by omega
  have one : (1 : UInt64) ≤ width.toUInt64 := by
    rw [UInt64.le_iff_toNat_le, veir_toNat_of_lt wFits]
    change 1 ≤ width
    omega
  have first : (width.toUInt64 - 1).toNat = width - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ one, veir_toNat_of_lt wFits]
    rfl
  have le : i.toUInt64 ≤ width.toUInt64 - 1 := by
    rw [UInt64.le_iff_toNat_le, veir_toNat_of_lt iFits, first]
    omega
  have opposite : (width.toUInt64 - 1 - i.toUInt64).toNat = width - 1 - i := by
    rw [UInt64.toNat_sub_of_le _ _ le, first, veir_toNat_of_lt iFits]
  have small := veir_memory_shift_safe endian width i bound inside
  have fits := veir_toNat_of_lt (show byteShift endian width i < 2^64 by omega)
  have shifted (word : UInt64) (n : Nat) (value : word.toNat = n) (bounds : n * 8 < 2^64) :
      evalBin .shl w64 word 3 = .ok (n * 8).toUInt64 := by
    simp [evalBin, BinOp.isShift, show w64.bits = 64 by rfl, runtime_mask64]
    congr 1
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftLeft, value, UInt64.toNat_mul, veir_toNat_of_lt (show n < 2^64 by omega)]
    change (n <<< 3) % 2^64 = (n * 8) % 2^64
    rw [Nat.shiftLeft_eq]
  refine ⟨?_, by simpa only [fits, show w64.bits = 64 by rfl] using small⟩
  cases endian
  · exact shifted _ i (veir_toNat_of_lt iFits) (by omega)
  · exact shifted _ (width - 1 - i) opposite (by omega)

/-- On a non-full trace, the emitted `event` prefix reaches `writeTrace`
    with the old trace count loaded from the arena. It does not change memory. -/
theorem veir_event_room_steps (blocks : Blocks) (arity : Nat) (setup : VeIR.Output) (layout : MemoryLayout)
    (slots firstLocalSlot capacity : Nat) (st : VeIRCore.State) (tr : Array RuntimeEvent)
    (countName testName : String) (capacityRef : Ref) (dest : VeIRCore.Block)
    (fixed : RuntimeFixed setup layout slots firstLocalSlot capacity st)
    (trace : TraceMatches capacity tr st) (traceRoom : VeIR.traceCountSlot < slots)
    (room : tr.size < capacity) (limit : capacity < 2^64)
    (capRead : st.integer w64 capacityRef = .ok capacity.toUInt64)
    (capDistinct : countName ≠ capacityRef.name) (distinct : testName ≠ countName)
    (destAt : blocks["writeTrace"]? = some dest) (args : dest.args = []) :
    let count := VeIR.intRef countName
    let guard : VeIRCore.Block := ⟨"event", [],
      #[.bind countName (.load .i64 (VeIR.ptrRef s!"%slot{VeIR.traceCountSlot}")),
        .bind testName (.icmp .ult w64 count capacityRef)],
      .condBr (VeIR.intRef testName w1) ⟨"writeTrace", []⟩ ⟨"trap", []⟩⟩
    ∃ next, Steps blocks arity ⟨guard, 0, st⟩ 3 ⟨dest, 0, next⟩ ∧
      next.integer w64 count = .ok tr.size.toUInt64 ∧ next.memory = st.memory ∧
      ∀ name, countName ≠ name → testName ≠ name → next.values[name]? = st.values[name]? := by
  let count := VeIR.intRef countName
  let word := tr.size.toUInt64
  let loaded := writeInt st countName w64 word
  let next := writeInt loaded testName w1 (truth (word < capacity.toUInt64))
  have load : execInstruction st (.bind countName (.load .i64 (VeIR.ptrRef s!"%slot{VeIR.traceCountSlot}"))) =
      .ok loaded := by
    rw [execInstruction, veir_runtime_read_slot fixed _ traceRoom _ trace.2.1]
    rfl
  have countRead : loaded.integer w64 count = .ok word := integer_insert st w64 count word rfl
  have cap := (integer_insert_other st countName (.int w64 word) w64 capacityRef capDistinct).trans capRead
  have lower : word < capacity.toUInt64 := by
    rw [UInt64.lt_iff_toNat_lt, veir_toNat_of_lt (show tr.size < 2^64 by omega), veir_toNat_of_lt limit]
    exact room
  refine ⟨next, .next (step_instruction rfl load) (veir_runtime_ult_steps blocks arity _ dest loaded 1 count
    capacityRef word _ testName _ _ countRead cap rfl rfl rfl (by simpa only [lower, ite_true] using destAt) args),
    (integer_insert_other loaded testName (.int w1 _) w64 count distinct).trans countRead, rfl, ?_⟩
  intro name n₁ n₂
  simp [next, loaded, Std.HashMap.getElem?_insert, n₁, n₂]

/-- The successful block following `requireInitialized` in `getByte`.
    Its SSA names can be read directly from the emitted block. -/
structure ByteLoadCode where
  label : String
  byteName : String
  extendedName : String
  bitsName : String
  accumName : String
  dataPtr : Ref
  amount : Ref
  successor : Ref

def ByteLoadCode.block (c : ByteLoadCode) : VeIRCore.Block :=
  ⟨c.label, [], #[.bind c.byteName (.load .i8 c.dataPtr),
    .bind c.extendedName (.zext w8 w64 (VeIR.intRef c.byteName w8)),
    .bind c.bitsName (.binop .shl w64 (VeIR.intRef c.extendedName) c.amount),
    .bind c.accumName (.binop .or w64 (VeIR.intRef "%accum") (VeIR.intRef c.bitsName))],
    .br ⟨"byteLoop", [c.successor, VeIR.intRef c.accumName]⟩⟩

def ByteLoadCode.writes (c : ByteLoadCode) : List String :=
  [c.byteName, c.extendedName, c.bitsName, c.accumName, "%index", "%accum"]

/-- The initialized-byte path executes the actual load, zero extension,
    shift and OR and branches back with the BNIL accumulator. -/
theorem veir_getByte_ready_steps (blocks : Blocks) (arity : Nat) (st : VeIRCore.State)
    (c : ByteLoadCode) (dest : VeIRCore.Block) (alloc : Allocation) (buffer : Buffer)
    (off i width : Nat) (endian : Endian) (byte : UInt8) (accum : UInt64)
    (widthBound : width ≤ 8) (inside : i < width)
    (found : blocks["byteLoop"]? = some dest)
    (args : dest.args = [VeIR.intRef "%index", VeIR.intRef "%accum"])
    (ptr : st.pointer c.dataPtr = .ok ⟨buffer, (off : Int)⟩)
    (backed : st.memory[buffer]? = some alloc) (kind : alloc.elem = .i8) (bound : off < alloc.size)
    (data : backingCell st buffer off = some byte.toUInt64)
    (amount : st.integer w64 c.amount = .ok (byteShift endian width i).toUInt64)
    (succ : st.integer w64 c.successor = .ok (i + 1).toUInt64)
    (oldAccum : st.integer w64 (VeIR.intRef "%accum") = .ok accum)
    (fresh : ∀ n ∈ [c.byteName, c.extendedName, c.bitsName, c.accumName], n ≠ c.successor.name)
    (amt1 : c.byteName ≠ c.amount.name) (amt2 : c.extendedName ≠ c.amount.name)
    (acc1 : c.byteName ≠ "%accum") (acc2 : c.extendedName ≠ "%accum") (acc3 : c.bitsName ≠ "%accum") :
    ∃ next, Steps blocks arity ⟨c.block, 0, st⟩ 5 ⟨dest, 0, next⟩ ∧
      next.integer w64 (VeIR.intRef "%index") = .ok (i + 1).toUInt64 ∧
      next.integer w64 (VeIR.intRef "%accum") = .ok (accum ||| (byte.toUInt64 <<< (byteShift endian width i).toUInt64)) ∧
      next.memory = st.memory ∧ ∀ name, name ∉ c.writes → next.values[name]? = st.values[name]? := by
  let shift := byteShift endian width i
  let bits := byte.toUInt64 <<< shift.toUInt64
  let merged := accum ||| bits
  let s₁ := writeInt st c.byteName w8 byte.toUInt64
  let s₂ := writeInt s₁ c.extendedName w64 byte.toUInt64
  let s₃ := writeInt s₂ c.bitsName w64 bits
  let s₄ := writeInt s₃ c.accumName w64 merged
  let mid := writeInt s₄ "%index" w64 (i + 1).toUInt64
  let next := writeInt mid "%accum" w64 merged
  have load : execInstruction st (.bind c.byteName (.load .i8 c.dataPtr)) = .ok s₁ := by
    rw [execInstruction, veir_load_backingCell st c.dataPtr .i8 buffer off alloc ptr backed kind bound, data]
    rfl
  have byteRead : s₁.integer w8 (VeIR.intRef c.byteName w8) = .ok byte.toUInt64 :=
    integer_insert st w8 (VeIR.intRef c.byteName w8) _ rfl
  have ext : execInstruction s₁ (.bind c.extendedName (.zext w8 w64 (VeIR.intRef c.byteName w8))) = .ok s₂ := by
    simp [execInstruction, evalOp, byteRead, show w8.bits < w64.bits by decide, bind, Except.bind, pure, Except.pure]
    rfl
  have extRead : s₂.integer w64 (VeIR.intRef c.extendedName) = .ok byte.toUInt64 :=
    integer_insert s₁ w64 (VeIR.intRef c.extendedName) _ rfl
  have amtRead : s₂.integer w64 c.amount = .ok shift.toUInt64 :=
    (integer_insert_other s₁ _ _ _ _ amt2).trans ((integer_insert_other st _ _ _ _ amt1).trans amount)
  have noShiftUB : ¬ shift.toUInt64.toNat ≥ 64 := by
    have safe := veir_memory_shift_safe endian width i widthBound inside
    rw [veir_toNat_of_lt (show shift < 2^64 by dsimp [shift]; omega)]
    exact Nat.not_le_of_lt safe
  have shifted : execInstruction s₂ (.bind c.bitsName (.binop .shl w64 (VeIR.intRef c.extendedName) c.amount)) = .ok s₃ := by
    have safeEval : evalBin .shl w64 byte.toUInt64 shift.toUInt64 = .ok bits := by
      simp only [evalBin, BinOp.isShift, show w64.bits = 64 by rfl, noShiftUB, decide_false,
        Bool.and_false, Bool.false_eq_true, ite_false, runtime_mask64]
      rfl
    simp only [execInstruction, evalOp, extRead, amtRead, safeEval, bind, Except.bind, pure, Except.pure]
    rfl
  have bitsRead : s₃.integer w64 (VeIR.intRef c.bitsName) = .ok bits := integer_insert s₂ w64 (VeIR.intRef c.bitsName) _ rfl
  have accumRead : s₃.integer w64 (VeIR.intRef "%accum") = .ok accum :=
    (integer_insert_other s₂ _ _ _ _ acc3).trans ((integer_insert_other s₁ _ _ _ _ acc2).trans
      ((integer_insert_other st _ _ _ _ acc1).trans oldAccum))
  have combine : execInstruction s₃ (.bind c.accumName (.binop .or w64 (VeIR.intRef "%accum") (VeIR.intRef c.bitsName))) = .ok s₄ := by
    simp [execInstruction, evalOp, accumRead, bitsRead, evalBin, BinOp.isShift, bind, Except.bind, pure, Except.pure]
    rfl
  have successorRead : s₄.integer w64 c.successor = .ok (i + 1).toUInt64 :=
    (integer_insert_other s₃ _ _ _ _ (fresh _ (by simp))).trans
      ((integer_insert_other s₂ _ _ _ _ (fresh _ (by simp))).trans
        ((integer_insert_other s₁ _ _ _ _ (fresh _ (by simp))).trans
          ((integer_insert_other st _ _ _ _ (fresh _ (by simp))).trans succ)))
  have mergedRead : s₄.integer w64 (VeIR.intRef c.accumName) = .ok merged := integer_insert s₃ w64 (VeIR.intRef c.accumName) _ rfl
  have moved : step blocks arity ⟨c.block, 4, s₄⟩ = .ok (.next ⟨dest, 0, next⟩) := by
    have tr := transferLoop blocks dest s₄ c.successor (VeIR.intRef c.accumName) _ merged found args successorRead mergedRead
    rw [step, show c.block.body[4]? = none from rfl]
    change (do return Step.next (← transfer blocks s₄ ⟨"byteLoop", [c.successor, VeIR.intRef c.accumName]⟩)) = _
    rw [tr]
    rfl
  have indexRead : mid.integer w64 (VeIR.intRef "%index") = .ok (i + 1).toUInt64 :=
    integer_insert s₄ w64 (VeIR.intRef "%index") _ rfl
  refine ⟨next, .next (step_instruction rfl load) (.next (step_instruction rfl ext)
    (.next (step_instruction rfl shifted) (.next (step_instruction rfl combine) (.next moved (.refl _))))),
    (integer_insert_other mid "%accum" (.int w64 merged) w64 (VeIR.intRef "%index") (by decide)).trans indexRead,
    integer_insert mid w64 (VeIR.intRef "%accum") merged rfl, rfl, ?_⟩
  intro name safe
  have other (n : String) (mem : n ∈ c.writes) : n ≠ name := fun h => safe (h ▸ mem)
  have b := other c.byteName (by simp [ByteLoadCode.writes])
  have e := other c.extendedName (by simp [ByteLoadCode.writes])
  have f := other c.bitsName (by simp [ByteLoadCode.writes])
  have g := other c.accumName (by simp [ByteLoadCode.writes])
  have x := other "%index" (by simp [ByteLoadCode.writes])
  have a := other "%accum" (by simp [ByteLoadCode.writes])
  simp [next, mid, s₄, s₃, s₂, s₁, Std.HashMap.getElem?_insert, b, e, f, g, x, a]

/-- The `putByte` block, including the source byte extraction and the
    paired data and initialization stores. -/
structure ByteStoreCode where
  shiftedName : String
  byteName : String
  dataPtr : Ref
  initPtr : Ref
  amount : Ref
  one : Ref
  successor : Ref

def ByteStoreCode.block (c : ByteStoreCode) : VeIRCore.Block :=
  ⟨"putByte", [], #[.bind c.shiftedName (.binop .lshr w64 (VeIR.intRef "%data") c.amount),
    .bind c.byteName (.trunc w64 w8 (VeIR.intRef c.shiftedName)),
    .store .i8 (VeIR.intRef c.byteName w8) c.dataPtr,
    .store .i8 c.one c.initPtr],
    .br ⟨"byteLoop", [c.successor, VeIR.intRef "%accum"]⟩⟩

def ByteStoreCode.writes (c : ByteStoreCode) : List String :=
  [c.shiftedName, c.byteName, "%index", "%accum"]

private def storedCell (st : VeIRCore.State) (b : Buffer) (a : Allocation) (i : Nat) (word : UInt64) : VeIRCore.State :=
  {st with memory := st.memory.insert b {a with cells := a.cells.insert i word}}

private theorem execStore8 (st : VeIRCore.State) (r ptr : Ref) (b : Buffer) (i : Nat) (a : Allocation) (word : UInt64)
    (read : st.integer w8 r = .ok word) (ptrAt : st.pointer ptr = .ok ⟨b, (i : Int)⟩)
    (backed : st.memory[b]? = some a) (elem : a.elem = .i8) (bound : i < a.size) :
    execInstruction st (.store .i8 r ptr) = .ok (storedCell st b a i word) := by
  simp [execInstruction, Element.width, read, ptrAt, checkedAccess, allocation, backed, elem, bound,
    storedCell, bind, Except.bind, pure, Except.pure]

local instance : LawfulBEq Buffer where
  eq_of_beq := by intro a b h; cases a <;> cases b <;> simp_all [BEq.beq, instBEqBuffer.beq]
  rfl := by intro a; cases a <;> simp [BEq.beq, instBEqBuffer.beq]

/-- Execute a store iteration's payload block. The same backing frames
    show that no arena, local-init, or trace cell is touched. -/
theorem veir_putByte_steps (blocks : Blocks) (arity : Nat) (st : VeIRCore.State)
    (c : ByteStoreCode) (dest : VeIRCore.Block) (dataAlloc initAlloc : Allocation)
    (region off flat i width : Nat) (endian : Endian) (word accum : UInt64)
    (widthBound : width ≤ 8) (inside : i < width)
    (found : blocks["byteLoop"]? = some dest)
    (args : dest.args = [VeIR.intRef "%index", VeIR.intRef "%accum"])
    (dataPtr : st.pointer c.dataPtr = .ok ⟨.region region, (off : Int)⟩)
    (initPtr : st.pointer c.initPtr = .ok ⟨.byteInit, (flat : Int)⟩)
    (dataAt : st.memory[Buffer.region region]? = some dataAlloc)
    (initAt : st.memory[Buffer.byteInit]? = some initAlloc)
    (dataKind : dataAlloc.elem = .i8) (dataBound : off < dataAlloc.size)
    (initKind : initAlloc.elem = .i8) (initBound : flat < initAlloc.size)
    (data : st.integer w64 (VeIR.intRef "%data") = .ok word)
    (one : st.integer w8 c.one = .ok 1)
    (amount : st.integer w64 c.amount = .ok (byteShift endian width i).toUInt64)
    (succ : st.integer w64 c.successor = .ok (i + 1).toUInt64)
    (oldAccum : st.integer w64 (VeIR.intRef "%accum") = .ok accum)
    (fresh : ∀ n ∈ [c.shiftedName, c.byteName], ∀ ref ∈
      [c.dataPtr, c.initPtr, c.one, c.successor, VeIR.intRef "%accum"], n ≠ ref.name) :
    ∃ next, Steps blocks arity ⟨c.block, 0, st⟩ 5 ⟨dest, 0, next⟩ ∧
      next.integer w64 (VeIR.intRef "%index") = .ok (i + 1).toUInt64 ∧
      next.integer w64 (VeIR.intRef "%accum") = .ok accum ∧
      (∀ (b : Buffer) j, backingCell next b j =
        if b = .region region ∧ j = off then some (byteAt endian width i word).toUInt64
        else if b = .byteInit ∧ j = flat then some 1 else backingCell st b j) ∧
      (∀ (b : Buffer), b ≠ .region region → b ≠ .byteInit → next.memory[b]? = st.memory[b]?) ∧
      next.memory[Buffer.region region]? = some
        {dataAlloc with cells := dataAlloc.cells.insert off (byteAt endian width i word).toUInt64} ∧
      next.memory[Buffer.byteInit]? = some {initAlloc with cells := initAlloc.cells.insert flat 1} ∧
      ∀ name, name ∉ c.writes → next.values[name]? = st.values[name]? := by
  let shift := (byteShift endian width i).toUInt64
  let shifted := word >>> shift
  let payload := (byteAt endian width i word).toUInt64
  let s₁ := writeInt st c.shiftedName w64 shifted
  let s₂ := writeInt s₁ c.byteName w8 payload
  let s₃ := storedCell s₂ (.region region) dataAlloc off payload
  let s₄ := storedCell s₃ .byteInit initAlloc flat 1
  let mid := writeInt s₄ "%index" w64 (i + 1).toUInt64
  let next := writeInt mid "%accum" w64 accum
  have noShiftUB : ¬ shift.toNat ≥ 64 := by
    have safe := veir_memory_shift_safe endian width i widthBound inside
    rw [show shift.toNat = byteShift endian width i from veir_toNat_of_lt (by omega)]
    omega
  have shiftStep : execInstruction st (.bind c.shiftedName (.binop .lshr w64 (VeIR.intRef "%data") c.amount)) = .ok s₁ := by
    change st.integer w64 c.amount = .ok shift at amount
    simp [execInstruction, evalOp, data, amount, evalBin, BinOp.isShift, show w64.bits = 64 by rfl,
      noShiftUB, bind, Except.bind, pure, Except.pure]
    rfl
  have shiftRead : s₁.integer w64 (VeIR.intRef c.shiftedName) = .ok shifted := integer_insert st w64 (VeIR.intRef c.shiftedName) _ rfl
  have truncates : mask 8 shifted = payload := by
    apply UInt64.toNat_inj.mp
    change (mask w8.bits shifted).toNat = shifted.toUInt8.toUInt64.toNat
    rw [mask_toNat]
    simp [w8]
  have truncStep : execInstruction s₁ (.bind c.byteName (.trunc w64 w8 (VeIR.intRef c.shiftedName))) = .ok s₂ := by
    simp [execInstruction, evalOp, shiftRead, show w8.bits = 8 by rfl,
      truncates, bind, Except.bind, pure, Except.pure]
    rfl
  have wordStill (ref : Ref) (w : Width) (h : ref ∈ [c.dataPtr, c.initPtr, c.one, c.successor, VeIR.intRef "%accum"]) :
      s₂.integer w ref = st.integer w ref :=
    (integer_insert_other s₁ _ _ _ _ (fresh _ (by simp) ref h)).trans
      (integer_insert_other st _ _ _ _ (fresh _ (by simp) ref h))
  have ptrStill (ref : Ref) (h : ref ∈ [c.dataPtr, c.initPtr, c.one, c.successor, VeIR.intRef "%accum"]) :
      s₂.pointer ref = st.pointer ref := by
    simp [s₂, s₁, VeIRCore.State.pointer, VeIRCore.State.lookup, Std.HashMap.getElem?_insert,
      fresh c.shiftedName (by simp) ref h, fresh c.byteName (by simp) ref h]
  have read : s₂.integer w8 (VeIR.intRef c.byteName w8) = .ok payload := integer_insert s₁ w8 (VeIR.intRef c.byteName w8) _ rfl
  have dp : s₂.pointer c.dataPtr = .ok ⟨.region region, (off : Int)⟩ := (ptrStill _ (by simp)).trans dataPtr
  have dataStep : execInstruction s₂ (.store .i8 (VeIR.intRef c.byteName w8) c.dataPtr) = .ok s₃ :=
    execStore8 s₂ _ _ _ off dataAlloc payload read dp dataAt dataKind dataBound
  have flagsAt : s₃.memory[Buffer.byteInit]? = some initAlloc := by simpa [s₃, storedCell, Std.HashMap.getElem?_insert] using initAt
  have fp : s₃.pointer c.initPtr = .ok ⟨.byteInit, (flat : Int)⟩ := (ptrStill _ (by simp)).trans initPtr
  have oneRead : s₃.integer w8 c.one = .ok 1 := (wordStill _ _ (by simp)).trans one
  have flagStep : execInstruction s₃ (.store .i8 c.one c.initPtr) = .ok s₄ :=
    execStore8 s₃ _ _ _ flat initAlloc 1 oneRead fp flagsAt initKind initBound
  have succRead : s₄.integer w64 c.successor = .ok (i + 1).toUInt64 := (wordStill _ _ (by simp)).trans succ
  have accumRead : s₄.integer w64 (VeIR.intRef "%accum") = .ok accum := (wordStill _ _ (by simp)).trans oldAccum
  have moved : step blocks arity ⟨c.block, 4, s₄⟩ = .ok (.next ⟨dest, 0, next⟩) := by
    have tr := transferLoop blocks dest s₄ c.successor (VeIR.intRef "%accum") _ accum found args succRead accumRead
    rw [step, show c.block.body[4]? = none from rfl]
    change (do return Step.next (← transfer blocks s₄ ⟨"byteLoop", [c.successor, VeIR.intRef "%accum"]⟩)) = _
    rw [tr]
    rfl
  have idx : mid.integer w64 (VeIR.intRef "%index") = .ok (i + 1).toUInt64 := integer_insert s₄ w64 (VeIR.intRef "%index") _ rfl
  refine ⟨next, .next (step_instruction rfl shiftStep) (.next (step_instruction rfl truncStep)
    (.next (step_instruction rfl dataStep) (.next (step_instruction rfl flagStep) (.next moved (.refl _))))),
    (integer_insert_other mid "%accum" (.int w64 accum) w64 (VeIR.intRef "%index") (by decide)).trans idx,
    integer_insert mid w64 (VeIR.intRef "%accum") accum rfl, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨put, run, _, frame₁⟩ := veir_store_backingCell s₂ c.dataPtr (VeIR.intRef c.byteName w8) .i8
      (.region region) off dataAlloc payload read dp dataAt dataKind dataBound
    obtain ⟨flag, runFlag, _, frame₂⟩ := veir_store_backingCell s₃ c.initPtr c.one .i8
      .byteInit flat initAlloc 1 oneRead fp flagsAt initKind initBound
    rw [dataStep] at run
    rw [flagStep] at runFlag
    cases Except.ok.inj run
    cases Except.ok.inj runFlag
    intro b j
    change backingCell s₄ b j = _
    rw [frame₂, frame₁]
    change (if b = .byteInit ∧ j = flat then some 1 else if b = .region region ∧ j = off then some payload
      else backingCell st b j) = _
    by_cases h : b = .byteInit
    · subst b; simp
    · by_cases r : b = .region region <;> simp [h, r] <;> rfl
  · intro b notRegion notFlags
    simp [next, mid, s₄, s₃, s₂, s₁, storedCell, Std.HashMap.getElem?_insert, Ne.symm notRegion, Ne.symm notFlags]
  · simp only [next, mid, s₄, s₃, s₂, s₁, storedCell, Std.HashMap.getElem?_insert]
    have different : (Buffer.byteInit == Buffer.region region) = false := rfl
    simp [different, payload]
  · simp [next, mid, s₄, storedCell]
  · intro name safe
    have other (n : String) (mem : n ∈ c.writes) : n ≠ name := fun h => safe (h ▸ mem)
    have s := other c.shiftedName (by simp [ByteStoreCode.writes])
    have b := other c.byteName (by simp [ByteStoreCode.writes])
    have x := other "%index" (by simp [ByteStoreCode.writes])
    have a := other "%accum" (by simp [ByteStoreCode.writes])
    simp [next, mid, s₄, s₃, s₂, s₁, storedCell, Std.HashMap.getElem?_insert, s, b, x, a]

/-- The operands and results of the nine operations in `byteStep`. -/
structure ByteStepCode where
  names : Fin 9 → String
  zero : Ref
  one : Ref
  three : Ref

def ByteStepCode.block (c : ByteStepCode) : VeIRCore.Block :=
  let n := c.names
  let idx := VeIR.intRef "%index"
  ⟨"byteStep", [], #[.bind (n 0) (.binop .sub w64 widthRef c.one),
    .bind (n 1) (.binop .sub w64 (VeIR.intRef (n 0)) idx),
    .bind (n 2) (.icmp .ne w64 (VeIR.intRef "%little") c.zero),
    .bind (n 3) (.select (VeIR.intRef (n 2) w1) idx (VeIR.intRef (n 1)) w64),
    .bind (n 4) (.binop .shl w64 (VeIR.intRef (n 3)) c.three),
    .bind (n 5) (.gepDyn .i8 (VeIR.ptrRef "%resolved") idx),
    .bind (n 6) (.gepDyn .i8 (VeIR.ptrRef "%resolvedInit") idx),
    .bind (n 7) (.binop .add w64 idx c.one),
    .bind (n 8) (.icmp .ne w64 (VeIR.intRef "%op") c.zero)],
    .condBr (VeIR.intRef (n 8) w1) ⟨"putByte", []⟩ ⟨"getByte", []⟩⟩

private def withValues (s : VeIRCore.State) (defs : List (String × Value)) : VeIRCore.State :=
  {s with values := defs.foldl (fun vals (key, value) => vals.insert key value) s.values}

private theorem withValues_keeps (s : VeIRCore.State) (defs : List (String × Value)) (name : String)
    (different : ∀ d ∈ defs, d.1 ≠ name) : (withValues s defs).values[name]? = s.values[name]? := by
  induction defs generalizing s with
  | nil => rfl
  | cons d rest ih =>
    let next : VeIRCore.State := {s with values := s.values.insert d.1 d.2}
    change (withValues next rest).values[name]? = _
    rw [ih _ (fun e h => different e (List.mem_cons_of_mem _ h))]
    simp [next, Std.HashMap.getElem?_insert, different d List.mem_cons_self]

private theorem withValues_append (s : VeIRCore.State) (xs ys : List (String × Value)) :
    withValues s (xs ++ ys) = withValues (withValues s xs) ys := by
  simp [withValues, List.foldl_append]

private theorem withValues_readInt (s : VeIRCore.State) (defs : List (String × Value)) (ref : Ref) (w : Width)
    (different : ∀ d ∈ defs, d.1 ≠ ref.name) : (withValues s defs).integer w ref = s.integer w ref := by
  simp only [VeIRCore.State.integer, VeIRCore.State.lookup, withValues_keeps s defs ref.name different]

private theorem withValues_readPtr (s : VeIRCore.State) (defs : List (String × Value)) (ref : Ref)
    (different : ∀ d ∈ defs, d.1 ≠ ref.name) : (withValues s defs).pointer ref = s.pointer ref := by
  simp only [VeIRCore.State.pointer, VeIRCore.State.lookup, withValues_keeps s defs ref.name different]

private theorem execBinAt {s : VeIRCore.State} {name : String} {l r : Ref} {a b v : UInt64}
    (op : BinOp) (left : s.integer w64 l = .ok a) (right : s.integer w64 r = .ok b)
    (evaluated : evalBin op w64 a b = .ok v) :
    execInstruction s (.bind name (.binop op w64 l r)) = .ok (withValues s [(name, .int w64 v)]) := by
  simp only [execInstruction, evalOp, left, right, evaluated, bind, Except.bind, pure, Except.pure]
  rfl

private theorem execGepAt {s : VeIRCore.State} {name : String} {base idx : Ref} {b : Buffer} {offset j : Nat}
    (alloc : Allocation) (ptr : s.pointer base = .ok ⟨b, (offset : Int)⟩)
    (read : s.integer w64 idx = .ok j.toUInt64) (k : j < 2^63)
    (backed : s.memory[b]? = some alloc) (kind : alloc.elem = .i8) :
    execInstruction s (.bind name (.gepDyn .i8 base idx)) =
      .ok (withValues s [(name, .ptr ⟨b, (offset + j : Nat)⟩)]) := by
  have size := veir_toNat_of_lt (show j < 2^64 by omega)
  rw [execInstruction, veir_gep_backingCell s .i8 base idx b offset j.toUInt64 alloc ptr read (by rwa [size]) backed kind, size]
  rfl

set_option maxHeartbeats 1600000 in
/-- Execute `byteStep` with defined pointers and a bounded loop index. The
    successor, resolved pointers and safe endian shift feed `putByte` or
    `getByte`, and the heap remains unchanged. -/
theorem veir_byteStep_steps (blocks : Blocks) (arity : Nat) (st : VeIRCore.State) (c : ByteStepCode)
    (region off flat i width : Nat) (endian : Endian) (write : Bool) (dest : VeIRCore.Block)
    (dataAlloc initAlloc : Allocation) (found : blocks[if write then "putByte" else "getByte"]? = some dest)
    (args : dest.args = []) (widthBound : width ≤ 8) (inside : i < width)
    (distinct : Function.Injective c.names)
    (fresh : ∀ j ref, ref ∈ [c.zero, c.one, c.three, widthRef, VeIR.intRef "%index", VeIR.intRef "%little",
      VeIR.intRef "%op", VeIR.ptrRef "%resolved", VeIR.ptrRef "%resolvedInit"] → c.names j ≠ ref.name)
    (zero : st.integer w64 c.zero = .ok 0) (one : st.integer w64 c.one = .ok 1)
    (three : st.integer w64 c.three = .ok 3)
    (span : st.integer w64 widthRef = .ok width.toUInt64)
    (index : st.integer w64 (VeIR.intRef "%index") = .ok i.toUInt64)
    (little : st.integer w64 (VeIR.intRef "%little") = .ok (truth (endian == .little)))
    (op : st.integer w64 (VeIR.intRef "%op") = .ok (truth write))
    (dataPtr : st.pointer (VeIR.ptrRef "%resolved") = .ok ⟨.region region, (off : Int)⟩)
    (initPtr : st.pointer (VeIR.ptrRef "%resolvedInit") = .ok ⟨.byteInit, (flat : Int)⟩)
    (dataAt : st.memory[Buffer.region region]? = some dataAlloc) (dataKind : dataAlloc.elem = .i8)
    (initAt : st.memory[Buffer.byteInit]? = some initAlloc) (initKind : initAlloc.elem = .i8) :
    ∃ next, Steps blocks arity ⟨c.block, 0, st⟩ 10 ⟨dest, 0, next⟩ ∧
      next.integer w64 (VeIR.intRef (c.names 4)) = .ok (byteShift endian width i).toUInt64 ∧
      next.pointer (VeIR.ptrRef (c.names 5)) = .ok ⟨.region region, (off + i : Nat)⟩ ∧
      next.pointer (VeIR.ptrRef (c.names 6)) = .ok ⟨.byteInit, (flat + i : Nat)⟩ ∧
      next.integer w64 (VeIR.intRef (c.names 7)) = .ok (i + 1).toUInt64 ∧ next.memory = st.memory ∧
      ∀ name, (∀ j, c.names j ≠ name) → next.values[name]? = st.values[name]? := by
  let n := c.names
  let back := width.toUInt64 - 1
  let opposite := back - i.toUInt64
  let le := endian == .little
  let chosen := if le then i.toUInt64 else opposite
  let amount := (byteShift endian width i).toUInt64
  let p : Pointer := ⟨.region region, (off + i : Nat)⟩
  let q : Pointer := ⟨.byteInit, (flat + i : Nat)⟩
  let result (j : Fin 9) : Value :=
    match j.val with
    | 0 => .int w64 back
    | 1 => .int w64 opposite
    | 2 => .int w1 (truth le)
    | 3 => .int w64 chosen
    | 4 => .int w64 amount
    | 5 => .ptr p
    | 6 => .ptr q
    | 7 => .int w64 (i + 1).toUInt64
    | _ => .int w1 (truth write)
  let d (k : Nat) : List (String × Value) := ((List.finRange 9).take k).map fun j => (n j, result j)
  let s (k : Nat) := withValues st (d k)
  have extend (k : Nat) (j : Fin 9) (eq : j.val = k) : s (k + 1) = withValues (s k) [(n j, result j)] := by
    have bound : k < (List.finRange 9).length := by simp [← eq, j.isLt]
    have atK : (List.finRange 9)[k] = j := by apply Fin.ext; simp [← eq]
    simp only [s, d, List.take_succ_eq_append_getElem bound, atK, List.map_append, List.map_cons, List.map_nil,
      withValues_append]
  have keeps {k : Nat} (r : Ref) (h : ∀ j, n j ≠ r.name) : (s k).values[r.name]? = st.values[r.name]? := by
    apply withValues_keeps
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    exact h j
  have input {k : Nat} (r : Ref) (w : Width) (v : UInt64) (read : st.integer w r = .ok v)
      (mem : r ∈ [c.zero, c.one, c.three, widthRef, VeIR.intRef "%index", VeIR.intRef "%little",
        VeIR.intRef "%op", VeIR.ptrRef "%resolved", VeIR.ptrRef "%resolvedInit"]) : (s k).integer w r = .ok v := by
    simpa only [VeIRCore.State.integer, VeIRCore.State.lookup, keeps r (fun j => fresh j r mem)] using read
  have pointer {k : Nat} (r : Ref) (ptr : Pointer) (read : st.pointer r = .ok ptr)
      (mem : r ∈ [c.zero, c.one, c.three, widthRef, VeIR.intRef "%index", VeIR.intRef "%little",
        VeIR.intRef "%op", VeIR.ptrRef "%resolved", VeIR.ptrRef "%resolvedInit"]) : (s k).pointer r = .ok ptr := by
    simpa only [VeIRCore.State.pointer, VeIRCore.State.lookup, keeps r (fun j => fresh j r mem)] using read
  have lastRead (j : Fin 9) (w : Width) (v : UInt64) (h : result j = .int w v) :
      (s (j.val+1)).integer w (VeIR.intRef (n j) w) = .ok v := by
    rw [extend j.val j rfl, h]
    exact integer_insert (s j.val) w (VeIR.intRef (n j) w) v rfl
  have lastPtr (j : Fin 9) (ptr : Pointer) (h : result j = .ptr ptr) :
      (s (j.val+1)).pointer (VeIR.ptrRef (n j)) = .ok ptr := by
    rw [extend j.val j rfl, h]
    exact runtime_pointer _ _ _ (by simp [withValues])
  have carryWord (k : Nat) (j current : Fin 9) (eq : current.val = k) (ne : current ≠ j) (w : Width) :
      (s (k+1)).integer w (VeIR.intRef (n j) w) = (s k).integer w (VeIR.intRef (n j) w) := by
    rw [extend k current eq]
    exact integer_insert_other _ _ _ _ _ (fun h => ne (distinct h))
  have carryPtr (k : Nat) (j current : Fin 9) (eq : current.val = k) (ne : current ≠ j) :
      (s (k+1)).pointer (VeIR.ptrRef (n j)) = (s k).pointer (VeIR.ptrRef (n j)) := by
    rw [extend k current eq]
    apply withValues_readPtr
    intro pair mem
    cases List.mem_singleton.mp mem
    exact fun h => ne (distinct h)
  have sub (a b : UInt64) : evalBin .sub w64 a b = .ok (a-b) := by
    simp [evalBin, BinOp.isShift, show w64.bits = 64 by rfl, runtime_mask64]
  have add : evalBin .add w64 i.toUInt64 1 = .ok (i+1).toUInt64 := by
    simp [evalBin, BinOp.isShift, show w64.bits = 64 by rfl, runtime_mask64]
  have neBit (b : Bool) : evalPred .ne w64 (truth b) 0 = b := by cases b <;> decide
  have shifted : evalBin .shl w64 chosen 3 = .ok amount := by
    let desired := match endian with | .little => i.toUInt64 | .big => width.toUInt64 - 1 - i.toUInt64
    have h : evalBin .shl w64 desired 3 = .ok amount := (veir_byteStep_shift endian width i widthBound inside).1
    have same : chosen = desired := by cases endian <;> rfl
    exact (congrArg (fun x => evalBin .shl w64 x 3) same).trans h
  have sel : evalOp (s 3) (.select (VeIR.intRef (n 2) w1) (VeIR.intRef "%index") (VeIR.intRef (n 1)) w64) =
      .ok (.int w64 chosen, s 3) := by
    have cmp : (s 3).integer w1 (VeIR.intRef (n 2) w1) = .ok (truth le) := lastRead 2 w1 (truth le) rfl
    have be := (carryWord 2 1 2 rfl (by decide) w64).trans (lastRead 1 w64 opposite rfl)
    have ix := input (k := 3) (VeIR.intRef "%index") w64 i.toUInt64 index (by simp)
    cases h : le <;> simp [evalOp, cmp, ix, be, h, truth, chosen, bind, Except.bind, pure, Except.pure]
  have readTest := lastRead 8 w1 (truth write) rfl
  have edge : step blocks arity ⟨c.block, 9, s 9⟩ = .ok (.next ⟨dest, 0, s 9⟩) :=
    step_empty_cond rfl rfl readTest found args
  have h₀ : execInstruction (s 0) c.block.body[0]! = .ok (s 1) := by
    rw [extend 0 0 rfl]
    exact execBinAt .sub span one (sub _ _)
  have h₁ : execInstruction (s 1) c.block.body[1]! = .ok (s 2) := by
    rw [extend 1 1 rfl]
    exact execBinAt .sub (lastRead 0 w64 back rfl) (input _ _ _ index (by simp)) (sub _ _)
  have h₂ : execInstruction (s 2) c.block.body[2]! = .ok (s 3) := by
    rw [extend 2 2 rfl]
    have run := execCmp64 .ne (input (k := 2) _ _ _ little (by simp)) (input (k := 2) _ _ _ zero (by simp))
      (name := n 2)
    rw [neBit] at run
    exact run
  have h₃ : execInstruction (s 3) c.block.body[3]! = .ok (s 4) := by
    rw [extend 3 3 rfl]
    change execInstruction (s 3) (.bind (n 3) (.select _ _ _ _)) = _
    rw [execInstruction, sel]
    rfl
  have h₄ : execInstruction (s 4) c.block.body[4]! = .ok (s 5) := by
    rw [extend 4 4 rfl]
    exact execBinAt .shl (lastRead 3 w64 chosen rfl) (input _ _ _ three (by simp)) shifted
  have h₅ : execInstruction (s 5) c.block.body[5]! = .ok (s 6) := by
    rw [extend 5 5 rfl]
    exact execGepAt dataAlloc (pointer _ _ dataPtr (by simp)) (input _ _ _ index (by simp)) (by omega) dataAt dataKind
  have h₆ : execInstruction (s 6) c.block.body[6]! = .ok (s 7) := by
    rw [extend 6 6 rfl]
    exact execGepAt initAlloc (pointer _ _ initPtr (by simp)) (input _ _ _ index (by simp)) (by omega) initAt initKind
  have h₇ : execInstruction (s 7) c.block.body[7]! = .ok (s 8) := by
    rw [extend 7 7 rfl]
    exact execBinAt .add (input _ _ _ index (by simp)) (input _ _ _ one (by simp)) add
  have h₈ : execInstruction (s 8) c.block.body[8]! = .ok (s 9) := by
    rw [extend 8 8 rfl]
    have run := execCmp64 .ne (input (k := 8) _ _ _ op (by simp)) (input (k := 8) _ _ _ zero (by simp))
      (name := n 8)
    rw [neBit] at run
    exact run
  refine ⟨s 9, .next (step_instruction rfl h₀) (.next (step_instruction rfl h₁) (.next (step_instruction rfl h₂)
    (.next (step_instruction rfl h₃) (.next (step_instruction rfl h₄) (.next (step_instruction rfl h₅)
    (.next (step_instruction rfl h₆) (.next (step_instruction rfl h₇) (.next (step_instruction rfl h₈)
    (.next edge (.refl _)))))))))), ?_, ?_, ?_, ?_, rfl, ?_⟩
  · exact (carryWord 8 4 8 rfl (by decide) _).trans ((carryWord 7 4 7 rfl (by decide) _).trans
      ((carryWord 6 4 6 rfl (by decide) _).trans ((carryWord 5 4 5 rfl (by decide) _).trans (lastRead 4 w64 amount rfl))))
  · exact (carryPtr 8 5 8 rfl (by decide)).trans ((carryPtr 7 5 7 rfl (by decide)).trans
      ((carryPtr 6 5 6 rfl (by decide)).trans (lastPtr 5 p rfl)))
  · exact (carryPtr 8 6 8 rfl (by decide)).trans ((carryPtr 7 6 7 rfl (by decide)).trans (lastPtr 6 q rfl))
  · exact (carryWord 8 7 8 rfl (by decide) _).trans (lastRead 7 w64 (i+1).toUInt64 rfl)
  · intro name safe
    exact keeps (VeIR.intRef name) safe

/-- Initialization check at the start of `getByte`. A zero flag reaches
    `trap`; a one flag enters the load body without altering its inputs. -/
theorem veir_getByte_flag_steps (blocks : Blocks) (arity : Nat) (st : VeIRCore.State)
    (read : ByteLoadCode) (flagName testName : String) (initPtr one : Ref) (flat : Nat)
    (alloc : Allocation) (initialized : Bool) (dest : VeIRCore.Block)
    (ptr : st.pointer initPtr = .ok ⟨.byteInit, (flat : Int)⟩)
    (backed : st.memory[Buffer.byteInit]? = some alloc) (kind : alloc.elem = .i8) (bound : flat < alloc.size)
    (flag : backingCell st .byteInit flat = some (truth initialized))
    (oneRead : st.integer w8 one = .ok 1) (different : flagName ≠ one.name)
    (found : blocks[if initialized then read.label else "trap"]? = some dest) (args : dest.args = []) :
    let guard : VeIRCore.Block := ⟨"getByte", [], #[.bind flagName (.load .i8 initPtr),
      .bind testName (.icmp .eq w8 (VeIR.intRef flagName w8) one)],
      .condBr (VeIR.intRef testName w1) ⟨read.label, []⟩ ⟨"trap", []⟩⟩
    ∃ next, Steps blocks arity ⟨guard, 0, st⟩ 3 ⟨dest, 0, next⟩ ∧ next.memory = st.memory ∧
      ∀ k, flagName ≠ k → testName ≠ k → next.values[k]? = st.values[k]? := by
  let s₁ := writeInt st flagName w8 (truth initialized)
  let next := writeInt s₁ testName w1 (truth initialized)
  have load : execInstruction st (.bind flagName (.load .i8 initPtr)) = .ok s₁ := by
    rw [execInstruction, veir_load_backingCell st initPtr .i8 .byteInit flat alloc ptr backed kind bound, flag]
    rfl
  have fromFlag : s₁.integer w8 (VeIR.intRef flagName w8) = .ok (truth initialized) :=
    integer_insert st w8 (VeIR.intRef flagName w8) _ rfl
  have fromOne : s₁.integer w8 one = .ok 1 := (integer_insert_other st _ _ _ _ different).trans oneRead
  have bit : evalPred .eq w8 (truth initialized) 1 = initialized := by cases initialized <;> decide
  have test : execInstruction s₁ (.bind testName (.icmp .eq w8 (VeIR.intRef flagName w8) one)) = .ok next := by
    simp [execInstruction, evalOp, fromFlag, fromOne, bit, bind, Except.bind, pure, Except.pure]
    rfl
  have decision : next.integer w1 (VeIR.intRef testName w1) = .ok (truth initialized) :=
    integer_insert s₁ w1 (VeIR.intRef testName w1) _ rfl
  refine ⟨next, .next (step_instruction rfl load) (.next (step_instruction rfl test)
    (.next (step_empty_cond rfl rfl decision found args) (.refl _))), rfl, ?_⟩
  intro k f t
  simp [next, s₁, Std.HashMap.getElem?_insert, f, t]

end Silmaril.Proofs.Machine.BNIL.VeIRSound
