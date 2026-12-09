module

public import Silmaril.X86.SqliteGetters.Guarded.Stock35401.Recipes
public import Silmaril.X86.SqliteGetters.Guarded.Stock35401.Field.Defs
import Silmaril.X86.SqliteGetters.Guarded.Thms

public section

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Proofs.X86.SqliteGetters.Guarded.Stock35401

open Silmaril.X86
open Silmaril.X86.SqliteGetters
open Silmaril.X86.SqliteGetters.Guarded
open Silmaril.X86.SqliteGetters.Guarded.Stock35401
open Silmaril.X86.Ext (HoldsLE Sz Narrow)
open Silmaril.X86.MemEvent (ext9Accesses ext9NewAccesses ext8Accesses ext8NewAccesses
  extAccesses rmEv rm8Ev memEv popEv)

private theorem spanFits {m : MState} {off width : Nat} {value : Word}
    (span : ReadSpan m.memory (m.core.read .rdi) off width value) :
    (m.core.read .rdi).toNat + off < 0x10000000000000000 := by
  have := span.2.1
  omega

private theorem fieldLoad {m : MState} {off width : Nat} {value : Word}
    (span : ReadSpan m.memory (m.core.read .rdi) off width value) :
    Ext.loadN m.memory (atBias (m.core.read .rdi) off) width =
      some ((value.setWidth (8 * width)).setWidth 64) := by
  have held : HoldsLE m.memory (atBias (m.core.read .rdi) off).toNat width value := by
    rw [atBias, Ext.toNat_add_ofNat (by have := span.2.1; omega)]
    exact span.2.2
  rw [Ext.loadN_of_holdsLE held]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

private theorem memAddress (s : State) (next : Word) (disp : BitVec 32) :
    (mem disp).addr s next = s.read .rdi + disp.signExtend 64 := by
  simp [mem, Ext.Mem.addr, Ext.Mem.ofReg]

private theorem checkedPath {body : Body} {query : Query} {cc : Compiler}
    (check : query.check cc query.maxReads body = true) (taken : Bool) :
    (query.path cc taken).check query.maxReads body = true := by
  obtain ⟨both, right⟩ := Bool.and_eq_true_iff.mp check
  cases taken
  · exact (Bool.and_eq_true_iff.mp both).2
  · exact right

private theorem finishValue {body : Body} {query : Query} {cc : Compiler} {bias exit : Word}
    {m : MState} {snapshot : BitVec 32} {taken : Bool} {value : Word}
    (mapped : Mapped body bias m) (check : query.check cc query.maxReads body = true)
    (stepBound : (query.path cc taken).length ≤ query.maxSteps)
    (readBound : (query.trace cc m snapshot).length ≤ query.maxReads + 1)
    (effect : ∃ flags rcx, (query.path cc taken).eval (atBias bias body.address) m =
      some (Final (if query.clobbersRCX cc then { m with core := m.core.write .rcx rcx } else m)
        exit value flags, query.trace cc m snapshot)) :
    Observes body bias m exit value
      (query.trace cc m snapshot) query.maxReads query.maxSteps (query.clobbersRCX cc) := by
  obtain ⟨flags, rcx, effect⟩ := effect
  exact ⟨_, flags, rcx, stepBound, readBound, eval_sound mapped.loaded (checkedPath check taken) effect⟩

private theorem finish {body : Body} {query : Query} {cc : Compiler} {bias exit : Word}
    {m : MState} {snapshot : BitVec 32} {taken : Bool}
    (mapped : Mapped body bias m) (check : query.check cc query.maxReads body = true)
    (stepBound : (query.path cc taken).length ≤ query.maxSteps)
    (readBound : (query.trace cc m snapshot).length ≤ query.maxReads + 1)
    (effect : ∃ flags rcx, (query.path cc taken).eval (atBias bias body.address) m =
      some (Final (if query.clobbersRCX cc then { m with core := m.core.write .rcx rcx } else m)
        exit (query.spec (m.core.read .rdi) snapshot) flags, query.trace cc m snapshot)) :
    Observes body bias m exit (query.spec (m.core.read .rdi) snapshot)
      (query.trace cc m snapshot) query.maxReads query.maxSteps (query.clobbersRCX cc) :=
  finishValue mapped check stepBound readBound effect

private theorem ripNext (anchor : Word) (p n : Nat) :
    atBias anchor p + BitVec.ofNat 64 n = atBias anchor (p + n) :=
  Ext.rip_advance anchor rfl

private theorem biasChain (anchor : Word) (p n : Nat) :
    atBias (atBias anchor p) n = atBias anchor (p + n) :=
  ripNext anchor p n

private theorem pcZero (anchor : Word) : atBias anchor 0 = anchor := by simp [atBias]

private theorem xorRax (s : State) (memory : Silmaril.Process.Memory) (n : Nat) :
    Ext.exec (.alu .d .xor (.reg .rax) .rax) s memory n =
      .ok { s.write .rax 0 with
        rip := s.rip + BitVec.ofNat 64 n, flags := Ext.logicFlagsN (0#32) } memory := by
  simp only [Ext.exec, Ext.retire, Ext.aluStep, Ext.readRM, Ext.writeRM,
    Ext.AluOp.resultN, Ext.AluOp.flagsN]
  erw [BitVec.xor_self]
  rfl

private theorem testRdi (s : State) (memory : Silmaril.Process.Memory) (n : Nat) :
    Ext.exec (.test .q (.reg .rdi) .rdi) s memory n =
      .ok { s with rip := s.rip + BitVec.ofNat 64 n, flags := Ext.logicFlagsN (s.read .rdi) } memory := by
  simp only [Ext.exec, Ext.retire, Ext.readRM, Sz.read, Sz.bits_q, BitVec.setWidth_eq, Option.map_some]
  erw [BitVec.and_self]

private theorem zeroLogic {n : Nat} (x : BitVec n) :
    Ext.Cond.e.eval (Ext.logicFlagsN x) = some (decide (x = 0#n)) := rfl

private theorem zeroSub (x y : Byte) :
    Ext.Cond.e.eval (Ext.subFlagsN x y) = some (decide (x = y)) := by
  change some (decide (x - y = 0#8)) = some (decide (x = y))
  simp [BitVec.sub_eq_iff_eq_add]

private theorem onlyBit {w bit : Nat} (x : BitVec w) (inRange : bit < w) :
    x &&& BitVec.ofNat w (2 ^ bit) = 0#w ↔ x.getLsbD bit = false := by
  rw [BitVec.eq_of_getLsbD_eq_iff]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_two_pow, BitVec.getLsbD_zero]
  constructor
  · intro h
    simpa [inRange] using h bit inRange
  · intro h i hi
    by_cases same : bit = i
    · subst i
      simp only [hi, decide_true, Bool.true_and, Bool.and_true, h, Nat.zero_testBit]
    · simp [same, hi]

private theorem smallMaskBit {w i k : Nat} (mask : k < 4) (above : ¬ i < 2) :
    (BitVec.ofNat w k).getLsbD i = false := by
  have bound : k < 2 ^ i := lt_of_lt_of_le mask (Nat.pow_le_pow_right (n := 2) (i := 2) (by decide) (by omega))
  simp only [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow bound, Bool.and_false]

/-- The mask after either shift leaves at most the two lowest result bits. -/
local macro "shift_bits" : tactic =>
  `(tactic| (
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro idx inRange
    by_cases low : idx < 2
    · have slots : idx = 0 ∨ idx = 1 := by omega
      rcases slots with atZero | atOne
      · simp [*, -BitVec.getLsbD_eq_getElem]
      · simp [*, -BitVec.getLsbD_eq_getElem]
    · have one32 := smallMaskBit (w := 32) (k := 1) (by decide) low
      have one64 := smallMaskBit (w := 64) (k := 1) (by decide) low
      have three32 := smallMaskBit (w := 32) (k := 3) (by decide) low
      have three64 := smallMaskBit (w := 64) (k := 3) (by decide) low
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero,
        one32, one64, three32, three64, Bool.and_false]))

private theorem testNoChange16 (x : BitVec 32) :
    ~~~(x.setWidth 16) &&& 0x0401#16 = 0#16 ↔ ~~~x &&& 0x0401#32 = 0#32 := by
  have widen : (~~~(x.setWidth 16) &&& 0x0401#16).setWidth 32 = ~~~x &&& 0x0401#32 := by
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i hi
    by_cases lo : i < 16
    · simp [lo, hi, -BitVec.getLsbD_eq_getElem]
    · have pow : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have bound : 0x0401 < 2 ^ i := lt_of_lt_of_le (by decide) pow
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_ofNat,
        Nat.testBit_lt_two_pow bound, Bool.and_false]
  rw [← widen]
  constructor
  · intro h
    simp only [h, BitVec.setWidth_zero]
  · intro h
    simpa only [BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 32), BitVec.setWidth_eq,
      BitVec.setWidth_zero] using congrArg (BitVec.setWidth 16) h

private def stmtField (explain : Bool) : FieldQuery :=
  if explain then .stmtIsExplain else .stmtReadonly

local macro "unfold_path" : tactic =>
  `(tactic| simp only [Query.path, Query.listing, Listing.path, bitfield, zero, one, testPtr, je,
    nearRet, movx, mov32, shr8, shr32, mask, cmpState, sete, signCount, List.take, List.drop,
    List.nil_append, List.cons_append, Nat.reduceAdd, stmtField, FieldQuery.query, Bool.false_eq_true, ite_true, ite_false])

local macro "evaluate_path" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [$hs,*, Path.eval, ret, base, Ext9.exec, Ext9.execNew, Ext8.exec, Ext8.execNew,
    Ext8.RM8.read, Ext8.RM8.write, Ext8.BReg.read, Ext8.BReg.write, Ext9.test16,
    Ext.exec, -Ext.exec.eq_12, -Ext.exec.eq_17, Ext.retire, Ext.readRM, Ext.readNarrow, Ext.writeRM, Ext.writeRM8, Ext.writeByte,
    Ext.aluStep, Ext.AluOp.resultN, Ext.AluOp.flagsN, Ext.ShiftOp.result, Ext.Count.raw,
    zeroLogic, zeroSub, xorRax, testRdi, BitVec.and_self, BitVec.xor_self,
    Narrow.bits, Narrow.bytes, Sz.bits, Sz.bytes, Sz.read, Sz.write, popWord, ripNext, biasChain, pcZero, Nat.add_assoc,
    memAddress, ext9Accesses, ext9NewAccesses, ext8Accesses, ext8NewAccesses, extAccesses,
    Layout.bindCountOffset, Layout.explainMask, Layout.explainShift, Layout.flagsOffset,
    Layout.fromBindMask, Layout.noChangeMask, Layout.readonlyMask, Layout.readonlyShift,
    Layout.runState, Layout.stmtBitsOffset, Layout.stmtStateOffset, Layout.subtypeMask, Layout.subtypeOffset,
    rmEv, rm8Ev, memEv, popEv])

local macro "finish_state" : tactic =>
  `(tactic| first | rfl | (dsimp only [State.write]; simp only [Machine.RegisterFile.write_shadow]; try rfl))

theorem bindParameterCountSound (cc : Compiler) {body : Body}
    (check : Query.bindParameterCount.check cc 1 body = true) :
    Query.bindParameterCount.Correct cc body := by
  intro bias m exit snapshot mapped abi ready
  have initial := mapped.rip
  by_cases h : m.core.read .rdi = 0#64
  · cases cc <;>
      refine finish (taken := true) mapped check (by decide) (by simp [Query.trace, h, Query.maxReads, Layout.subtypeMask]) ?_
    · refine ⟨Ext.logicFlagsN (0#64), 0, ?_⟩
      unfold_path
      evaluate_path [initial, h, abi.returnSlot, Final, BufferLeaf.returnCore,
        fieldRead, returnRead, Query.trace, Query.spec, Query.clobbersRCX]
      finish_state
    · refine ⟨Ext.logicFlagsN (0#32), 0, ?_⟩
      unfold_path
      evaluate_path [initial, h, abi.returnSlot, Final, BufferLeaf.returnCore,
        fieldRead, returnRead, Query.trace, Query.spec, Query.clobbersRCX]
      finish_state
  · have span := ready h
    have fits := spanFits span
    simp [Layout.bindCountOffset] at fits
    have load := fieldLoad span
    simp [atBias, Layout.bindCountOffset] at load
    cases cc <;>
      refine finish (taken := false) mapped check (by decide) (by simp [Query.trace, h, Query.maxReads, Layout.subtypeMask]) ?_ <;>
      refine ⟨Ext.logicFlagsN (m.core.read .rdi), 0, ?_⟩ <;>
      unfold_path <;>
      evaluate_path [initial, h, load, Nat.mod_eq_of_lt fits, abi.returnSlot,
        Final, BufferLeaf.returnCore, fieldRead, returnRead, Query.trace, Query.spec, Query.clobbersRCX]
    all_goals finish_state

theorem stmtBusySound (cc : Compiler) {body : Body}
    (check : Query.stmtBusy.check cc 1 body = true) :
    Query.stmtBusy.Correct cc body := by
  intro bias m exit snapshot mapped abi ready
  have initial := mapped.rip
  by_cases h : m.core.read .rdi = 0#64
  · cases cc <;>
      refine finish (taken := true) mapped check (by decide) (by simp [Query.trace, h, Query.maxReads, Layout.subtypeMask]) ?_ <;>
      refine ⟨Ext.logicFlagsN (0#64), 0, ?_⟩ <;> unfold_path <;>
      evaluate_path [initial, h, abi.returnSlot, Final, BufferLeaf.returnCore,
        returnRead, Query.trace, Query.spec, Query.clobbersRCX] <;> finish_state
  · have span := ready h
    have fits := spanFits span
    simp [Layout.stmtStateOffset] at fits
    have load := fieldLoad span
    simp [atBias, Layout.stmtStateOffset] at load
    cases cc <;>
      refine finish (taken := false) mapped check (by decide) (by simp [Query.trace, h, Query.maxReads, Layout.subtypeMask]) ?_ <;>
      refine ⟨Ext.subFlagsN (snapshot.setWidth 8) 2#8, 0, ?_⟩ <;> unfold_path <;>
      evaluate_path [initial, h, load, Nat.mod_eq_of_lt fits, abi.returnSlot, fieldRead, returnRead,
        Final, BufferLeaf.returnCore, Query.trace, Query.spec, Query.clobbersRCX]
    all_goals finish_state
    all_goals split <;> simp_all

theorem valueSubtypeSound (cc : Compiler) {body : Body}
    (check : Query.valueSubtype.check cc 2 body = true) :
    Query.valueSubtype.Correct cc body := by
  intro bias m exit snapshot mapped abi ready
  have initial := mapped.rip
  have loadFlags := fieldLoad ready.1
  have fitsFlags := spanFits ready.1
  simp [Layout.flagsOffset] at fitsFlags
  simp [atBias, Layout.flagsOffset] at loadFlags
  let flag : Byte := ((snapshot.setWidth 64) >>> 8).setWidth 8 &&& 8#8
  have flagValue : (flag = 0#8) ↔ snapshot &&& 0x0800#32 = 0#32 := by
    dsimp [flag]
    change ((snapshot.setWidth 64 >>> 8).setWidth 8 &&& BitVec.ofNat 8 (2 ^ 3) = 0#8) ↔
      snapshot &&& BitVec.ofNat 32 (2 ^ 11) = 0#32
    rw [onlyBit _ (by decide), onlyBit _ (by decide)]
    simp
  by_cases h : snapshot &&& 0x0800#32 = 0#32
  · have atZero : flag = 0#8 := flagValue.mpr h
    dsimp [flag] at atZero
    cases cc <;>
      refine finish (taken := true) mapped check (by decide) (by simp [Query.trace, h, Query.maxReads, Layout.subtypeMask]) ?_ <;>
      refine ⟨Ext.logicFlagsN flag, 0, ?_⟩ <;> unfold_path <;>
      evaluate_path [initial, loadFlags, Nat.mod_eq_of_lt fitsFlags, flag, atZero, flagValue, h,
        abi.returnSlot, fieldRead, returnRead, Final, BufferLeaf.returnCore, Query.trace, Query.spec,
        Query.clobbersRCX] <;> finish_state
  · have notZero : flag ≠ 0#8 := fun hz => h (flagValue.mp hz)
    dsimp [flag] at notZero
    have span := ready.2 h
    have fits := spanFits span
    simp [Layout.subtypeOffset] at fits
    have load := fieldLoad span
    simp [atBias, Layout.subtypeOffset] at load
    have value : ((((snapshot.setWidth 64) >>> 24).setWidth 8).setWidth 64 : Word) =
        (snapshot.setWidth 64 >>> 24) := by
      apply BitVec.eq_of_getLsbD_eq_iff.mpr
      intro i hi
      by_cases low : i < 8
      · simp [hi, low]
      · have above : 32 ≤ 24 + i := by omega
        simp [hi, low, BitVec.getLsbD_of_ge _ _ above]
    cases cc <;>
      refine finish (taken := false) mapped check (by decide) (by simp [Query.trace, h, Query.maxReads, Layout.subtypeMask]) ?_ <;>
      refine ⟨Ext.logicFlagsN flag, 0, ?_⟩ <;> unfold_path <;>
      evaluate_path [initial, loadFlags, Nat.mod_eq_of_lt fitsFlags, flag, notZero, flagValue, h,
        load, Nat.mod_eq_of_lt fits, fieldRead, returnRead, abi.returnSlot, Final,
        BufferLeaf.returnCore, Query.trace, Query.spec, Query.clobbersRCX]
    all_goals finish_state
    all_goals rw [value]

private theorem stmtFieldExecutes (explain : Bool) (cc : Compiler) {body : Body}
    (check : (stmtField explain).query.check cc 1 body = true) :
    (stmtField explain).Executes cc body := by
  intro bias m exit raw mapped abi readable
  have initial := mapped.rip
  by_cases h : m.core.read .rdi = 0#64
  · let flags := match explain, cc with
      | true, .clang => Ext.logicFlagsN (0#32)
      | _, _ => Ext.logicFlagsN (0#64)
    cases explain <;> cases cc <;>
      refine finishValue (snapshot := raw) (taken := true) mapped check (by decide)
        (by simp [stmtField, FieldQuery.query, Query.trace, Query.maxReads, h]) ⟨flags, 0, ?_⟩ <;>
      unfold_path <;>
      evaluate_path [initial, h, flags, abi.returnSlot, Final, BufferLeaf.returnCore, returnRead,
        stmtField, FieldQuery.query, FieldQuery.observe, FieldQuery.nullable, FieldQuery.result,
        Query.trace, Query.clobbersRCX] <;>
      finish_state
  · have span : ReadSpan m.memory (m.core.read .rdi) Layout.stmtBitsOffset
        ((stmtField explain).readBytes cc) (raw.setWidth 64) := by
      cases explain <;> exact readable h
    have fits := spanFits span
    simp [Layout.stmtBitsOffset] at fits
    have load := fieldLoad span
    let shift : Nat := if explain then 2 else 6
    let imm : BitVec 32 := if explain then 3 else 1
    let shifted := match cc with
      | .gcc => ((raw.setWidth 8) >>> shift).setWidth 32
      | .clang => raw >>> shift
    let flags := Ext.logicFlagsN (shifted &&& imm)
    cases explain <;> cases cc <;>
      simp [stmtField, FieldQuery.readBytes, FieldQuery.prefixBytes, atBias, Layout.stmtBitsOffset] at load <;>
      refine finishValue (snapshot := raw) (taken := false) mapped check (by decide)
        (by simp [stmtField, FieldQuery.query, Query.trace, Query.maxReads, h]) ⟨flags, 0, ?_⟩ <;>
      unfold_path <;>
      evaluate_path [initial, h, load, Nat.mod_eq_of_lt fits, abi.returnSlot, fieldRead, returnRead,
        Final, BufferLeaf.returnCore, stmtField, FieldQuery.query, FieldQuery.observe, FieldQuery.nullable,
        FieldQuery.prefixBytes, FieldQuery.result, Query.trace, Query.clobbersRCX, flags, shifted, shift, imm]
    all_goals
      finish_state
      constructor
      · congr 2; shift_bits
      · congr 1; shift_bits

theorem stmtReadonlyExecutes (cc : Compiler) {body : Body}
    (check : Query.stmtReadonly.check cc 1 body = true) :
    FieldQuery.stmtReadonly.Executes cc body :=
  stmtFieldExecutes false cc check

theorem stmtIsExplainExecutes (cc : Compiler) {body : Body}
    (check : Query.stmtIsExplain.check cc 1 body = true) :
    FieldQuery.stmtIsExplain.Executes cc body :=
  stmtFieldExecutes true cc check

theorem valueFromBindExecutes (cc : Compiler) {body : Body}
    (check : Query.valueFromBind.check cc 1 body = true) :
    FieldQuery.valueFromBind.Executes cc body := by
  intro bias m exit raw mapped abi readable
  have fits : (m.core.read .rdi).toNat + 20 < 0x10000000000000000 := spanFits readable
  have initial := mapped.rip
  have load := fieldLoad (off := Layout.flagsOffset) readable
  let shifted := match cc with
    | .gcc => ((raw.setWidth 8) >>> 6).setWidth 32
    | .clang => raw >>> 6
  let flags := Ext.logicFlagsN (shifted &&& 1#32)
  cases cc <;>
    simp [FieldQuery.readBytes, FieldQuery.prefixBytes, atBias, Layout.flagsOffset] at load <;>
    refine finishValue (snapshot := raw) (taken := false) mapped check (by decide) (by rfl) ⟨flags, 0, ?_⟩ <;>
    unfold_path <;>
    evaluate_path [initial, load, Nat.mod_eq_of_lt fits, abi.returnSlot, Final, BufferLeaf.returnCore,
      fieldRead, returnRead, FieldQuery.query, FieldQuery.observe, FieldQuery.nullable,
      FieldQuery.prefixBytes, FieldQuery.result, Query.trace, Query.clobbersRCX, flags, shifted]
  all_goals
    finish_state
    constructor
    · congr 2; shift_bits
    · congr 1; shift_bits

theorem valueNoChangeExecutes (cc : Compiler) {body : Body}
    (check : Query.valueNoChange.check cc 1 body = true) :
    FieldQuery.valueNoChange.Executes cc body := by
  intro bias m exit raw mapped abi readable
  have fits : (m.core.read .rdi).toNat + 20 < 0x10000000000000000 := spanFits readable
  have initial := mapped.rip
  have load := fieldLoad (off := Layout.flagsOffset) readable
  cases cc <;>
    simp [FieldQuery.readBytes, FieldQuery.prefixBytes, atBias, Layout.flagsOffset] at load <;>
    refine finishValue (snapshot := raw) (taken := false) mapped check (by decide) (by rfl) ?_
  · refine ⟨Ext.logicFlagsN (~~~(raw.setWidth 16) &&& 0x0401#16), 0, ?_⟩
    unfold_path
    evaluate_path [initial, load, Nat.mod_eq_of_lt fits, abi.returnSlot, Final, BufferLeaf.returnCore,
      fieldRead, returnRead, FieldQuery.query, FieldQuery.observe, FieldQuery.nullable,
      FieldQuery.prefixBytes, FieldQuery.result, Query.trace, Query.clobbersRCX]
    finish_state
    congr 2
    simp only [← testNoChange16 ((raw.setWidth 16).setWidth 32),
      BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 32), BitVec.setWidth_eq]
    split <;> rfl
  · refine ⟨Ext.logicFlagsN (~~~raw &&& 0x0401#32), (~~~raw).setWidth 64, ?_⟩
    unfold_path
    evaluate_path [initial, load, Nat.mod_eq_of_lt fits, abi.returnSlot, Final, BufferLeaf.returnCore,
      fieldRead, returnRead, FieldQuery.query, FieldQuery.observe, FieldQuery.nullable,
      FieldQuery.prefixBytes, FieldQuery.result, Query.trace, Query.clobbersRCX]
    finish_state
    congr 2
    simp only [← testNoChange16 raw, ← testNoChange16 ((raw.setWidth 16).setWidth 32),
      BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 32), BitVec.setWidth_eq]
    split <;> rfl

private theorem sameResult (query : Query) (snapshot : BitVec 32) {left right : Word}
    (sameNull : left = 0#64 ↔ right = 0#64) : query.spec left snapshot = query.spec right snapshot := by
  cases query <;> simp [Query.spec, sameNull]

theorem agree {query : Query} {gccBody clangBody : Body}
    (gcc : query.Correct .gcc gccBody) (clang : query.Correct .clang clangBody) :
    query.Agree gccBody clangBody := by
  intro _ _ _ _ _ _ _ arg gccMapped clangMapped gccABI clangABI gccReady clangReady
  refine ⟨gcc gccMapped gccABI gccReady, ?_⟩
  rw [sameResult query _ arg]
  exact clang clangMapped clangABI clangReady

end Silmaril.Proofs.X86.SqliteGetters.Guarded.Stock35401
