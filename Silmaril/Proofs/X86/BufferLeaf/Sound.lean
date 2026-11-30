module

public import Silmaril.X86.BufferLeaf.Defs

public section

namespace Silmaril.Proofs.X86.BufferLeaf

open Silmaril.X86 (State MState Word Byte)
open Silmaril.X86.Ext Silmaril.X86.BufferLeaf
open Silmaril.X86.MemEvent (Event extAccesses memEv rmEv popEv)
open Silmaril.Process (Memory)
open Silmaril.Machine.LittleEndian (wordByte)

theorem returns {exit : Word} {m t : MState} {accesses : List Silmaril.X86.MemEvent.Event}
    (h : ReturnsWithAccesses exit m t accesses) : Returns exit m t := by
  induction h with
  | ret _ step => exact Returns.intro (Runs.nil _) step
  | next _ step _ ih =>
    obtain ⟨n, mid, run, ret⟩ := ih
    exact Returns.intro (Runs.cons step (show Runs exit n _ mid from run)) ret

private abbrev bufMem : Mem := Mem.ofReg .rdi none 0

private theorem bufMem_addr (s : State) (next : Word) :
    bufMem.addr s next = s.read .rdi := by
  simp [Mem.addr, Mem.ofReg]

private theorem fetch_at {m : MState} {entry : Word} {code : List Byte} {offset len : Nat}
    {i : Instr} (loaded : Loaded m.memory entry code)
    (rip : m.core.rip = entry + BitVec.ofNat 64 offset)
    (fits : offset + len ≤ code.length)
    (decoded : decode ((code.drop offset).take len) = some (i, len)) :
    fetch m.memory m.core.rip.toNat = .decoded i len := by
  have pos := (decode_length decoded).2.1
  rw [rip, loaded.toNat_add (by omega)]
  exact fetch_eq_decoded_iff.mpr ⟨_, loaded.fetchBytes_sub pos fits, decoded⟩

private theorem leBytes_pack (a b c d : Byte) :
    leBytes ((packBE d c b a).setWidth 64) 4 = [a, b, c, d] := by
  simp only [leBytes, List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [wordByte, packBE, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_append]
    iterate 8 (rcases i with _ | i; · simp)
    omega

theorem swap_pack (a b c d : Byte) :
    byteSwap32 (packBE d c b a) = packBE a b c d := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [byteSwap32, packBE, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  iterate 32 (rcases i with _ | i; · simp)
  omega

private theorem swap_value (v : Word) :
    byteSwap32 (v.setWidth 32) =
      packBE (v.extractLsb' 0 8) (v.extractLsb' 8 8) (v.extractLsb' 16 8) (v.extractLsb' 24 8) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [byteSwap32, packBE, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_setWidth]
  iterate 32 (rcases i with _ | i; · simp)
  omega

theorem store_bytes (v : BitVec 32) :
    leBytes ((byteSwap32 v).setWidth 64) 4 = unpackBE v := by
  simp only [leBytes, List.ofFn_succ, List.ofFn_zero, unpackBE, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [wordByte, byteSwap32, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    iterate 8 (rcases i with _ | i; · simp)
    omega

private theorem followedByReturn {exit : Word} {m mid t : MState} {first last : List Event}
    (steps : ContinuesWithAccesses exit m mid first) (ret : ReturnsWithAccesses exit mid t last) :
    ReturnsWithAccesses exit m t (first ++ last) := by
  induction steps with
  | nil => exact ret
  | next fetched stepped _ ih =>
    simpa only [List.append_assoc] using ReturnsWithAccesses.next fetched stepped (ih ret)

private theorem getSteps {boundary : Boundary} {entry exit : Word} {m : MState}
    (loaded : Loaded m.memory entry (Rule.get4.encoding boundary)) (entered : m.core.rip = entry)
    {a b c d : Byte} (read : m.memory.readBytes (m.core.read .rdi).toNat 4 = some [a, b, c, d]) :
    ContinuesWithAccesses exit m
      ⟨{ m.core.write .rax ((packBE a b c d).setWidth 64) with rip := entry + 4 }, m.memory⟩
      [⟨.load, (m.core.read .rdi).toNat, 4, false⟩] := by
  let code := Rule.get4.encoding boundary
  let little : Word := (packBE d c b a).setWidth 64
  let big : Word := (packBE a b c d).setWidth 64
  let m1 : MState := ⟨{ m.core.write .rax little with rip := entry + 2 }, m.memory⟩
  let m2 : MState := ⟨{ m.core.write .rax big with rip := entry + 4 }, m.memory⟩
  have rip0 : m.core.rip = entry + BitVec.ofNat 64 0 := by simpa using entered
  have decode0 : decode ((code.drop 0).take 2) = some (.load .d .rax bufMem, 2) := by
    cases boundary <;> decide +kernel
  have decode2 : decode ((code.drop 2).take 2) = some (.bswap .d .rax, 2) := by
    cases boundary <;> decide +kernel
  have fits0 : 0 + 2 ≤ code.length := by cases boundary <;> decide +kernel
  have fits2 : 2 + 2 ≤ code.length := by cases boundary <;> decide +kernel
  have held : HoldsLE m.memory (m.core.read .rdi).toNat 4 little := by
    simpa [HoldsLE, little, leBytes_pack] using read
  have step0 : stepOpt exit m = some m1 := by
    apply stepOpt_load_mk loaded rip0 fits0 decode0 (width := 4) (by rw [bufMem_addr]) rfl held
    have bound := (packBE d c b a).isLt
    simp [little, BitVec.toNat_setWidth, Nat.mod_eq_of_lt bound]
  have step2 : stepOpt exit m1 = some m2 := by
    have s := stepOpt_bswap_mk (exit := exit) (m := m1) loaded (show m1.core.rip = _ from rfl)
      fits2 decode2 (result := big) (by simp [Sz.read, byteSwap, m1, little, big, swap_pack])
    simpa [m1, m2, State.write, Silmaril.Machine.RegisterFile.write] using s
  have steps := ContinuesWithAccesses.next (fetch_at (m := m) loaded rip0 fits0 decode0) step0
    (ContinuesWithAccesses.next (fetch_at (m := m1) loaded rfl fits2 decode2) step2 (.nil m2))
  simpa [m2, big, extAccesses, memEv, bufMem_addr, Sz.bytes] using steps

private theorem putSteps {boundary : Boundary} {entry exit : Word} {m : MState}
    (loaded : Loaded m.memory entry (Rule.put4.encoding boundary)) (entered : m.core.rip = entry)
    (write : m.memory.Permitted .write (m.core.read .rdi).toNat 4) :
    ∃ after : Memory,
      ContinuesWithAccesses exit m
        ⟨{ m.core.write .rsi (swappedArgument m) with rip := entry + 4 }, after⟩
        [⟨.store, (m.core.read .rdi).toNat, 4, false⟩] ∧
      Stored m.memory after (m.core.read .rdi).toNat (unpackBE ((m.core.read .rsi).setWidth 32)) := by
  let code := Rule.put4.encoding boundary
  let buf := (m.core.read .rdi).toNat
  let swapped : Word := (byteSwap32 ((m.core.read .rsi).setWidth 32)).setWidth 64
  let m1 : MState := ⟨{ m.core.write .rsi swapped with rip := entry + 2 }, m.memory⟩
  have rip0 : m.core.rip = entry + BitVec.ofNat 64 0 := by simpa using entered
  have decode0 : decode ((code.drop 0).take 2) = some (.bswap .d .rsi, 2) := by
    cases boundary <;> decide +kernel
  have decode2 : decode ((code.drop 2).take 2) = some (.mov .d (.mem bufMem) .rsi, 2) := by
    cases boundary <;> decide +kernel
  have fits0 : 0 + 2 ≤ code.length := by cases boundary <;> decide +kernel
  have fits2 : 2 + 2 ≤ code.length := by cases boundary <;> decide +kernel
  have step0 : stepOpt exit m = some m1 :=
    stepOpt_bswap_mk loaded rip0 fits0 decode0 rfl
  obtain ⟨after, step2, stored⟩ :=
    stepOpt_store_reg_mk (exit := exit) (m := m1) loaded (show m1.core.rip = _ from rfl)
      fits2 decode2 (address := buf) (width := 4) (by simp [bufMem_addr, m1, buf]) rfl
      (value := swapped) (by simp [m1, Sz.read, swapped]) write
  let m2 : MState := ⟨{ m.core.write .rsi swapped with rip := entry + 4 }, after⟩
  have step2' : stepOpt exit m1 = some m2 := step2
  have steps := ContinuesWithAccesses.next (fetch_at (m := m) loaded rip0 fits0 decode0) step0
    (ContinuesWithAccesses.next (fetch_at (m := m1) loaded rfl fits2 decode2) step2' (.nil m2))
  refine ⟨after, ?_, ?_⟩
  · simpa [m1, m2, buf, swapped, swap_value, swappedArgument, extAccesses, rmEv, memEv,
      bufMem_addr, Sz.bytes] using steps
  · simpa [swapped, store_bytes] using stored

private theorem getCorrect (entry : Word) : Correct .get4 entry Rule.get4.bytes := by
  intro m exit loaded h
  dsimp only [Effect]
  intro a b c d read
  let m2 : MState :=
    ⟨{ m.core.write .rax ((packBE a b c d).setWidth 64) with rip := entry + 4 }, m.memory⟩
  have steps := getSteps (boundary := .ret) (exit := exit) loaded h.rip read
  have decode4 : decode ((Rule.get4.bytes.drop 4).take 1) = some (.ret, 1) := by decide +kernel
  have ret4 := step_returned_ret_mk (m := m2) loaded (show m2.core.rip = _ from rfl)
    (by decide +kernel) decode4 (by simpa [m2] using h.slot)
  have tail := ReturnsWithAccesses.ret (fetch_at (m := m2) loaded rfl (by decide +kernel) decode4) ret4
  simpa [m2, returnCore, State.write, State.read, Silmaril.Machine.RegisterFile.write,
    extAccesses, popEv] using followedByReturn steps tail

private theorem putCorrect (entry : Word) : Correct .put4 entry Rule.put4.bytes := by
  intro m exit loaded h
  dsimp only [Effect]
  intro write slotSep codeSep
  obtain ⟨after, steps, stored⟩ := putSteps (boundary := .ret) (exit := exit) loaded h.rip write
  let m2 : MState := ⟨{ m.core.write .rsi (swappedArgument m) with rip := entry + 4 }, after⟩
  have loadedAfter := loaded.of_stored stored
    (by simpa [Silmaril.X86.BufferLeaf.Disjoint, Or.comm, unpackBE] using codeSep)
  have slot : HoldsLE after (m2.core.read .rsp).toNat 8 exit := by
    have frames := stored.readWith_disjoint .read (m.core.read .rsp).toNat 8
      (by simpa [Silmaril.X86.BufferLeaf.Disjoint, Or.comm, unpackBE] using slotSep)
    simpa [HoldsLE, Memory.readBytes, m2, frames] using h.slot
  have decode4 : decode ((Rule.put4.bytes.drop 4).take 1) = some (.ret, 1) := by decide +kernel
  have ret4 := step_returned_ret_mk (m := m2) loadedAfter (show m2.core.rip = _ from rfl)
    (by decide +kernel) decode4 slot
  have tail := ReturnsWithAccesses.ret (fetch_at (m := m2) loadedAfter rfl
    (by decide +kernel) decode4) ret4
  refine ⟨after, ?_, stored⟩
  simpa [m2, returnCore, State.write, State.read, Silmaril.Machine.RegisterFile.write,
    extAccesses, popEv] using followedByReturn steps tail

theorem check_sound {rule : Rule} {entry : Word} {code : List Byte}
    (accepted : check rule code = true) : Correct rule entry code := by
  have eq : code = rule.bytes := of_decide_eq_true (by simpa [check] using accepted)
  subst code
  cases rule
  · exact getCorrect entry
  · exact putCorrect entry

theorem checkObject_sound {rule : Rule} {obj : Object} (accepted : checkObject rule obj = true) :
    ObjectCorrect rule obj := by
  rcases obj with ⟨code, offset, boundary⟩
  have same : code = rule.encoding boundary := by simpa [checkObject] using accepted
  subst code
  dsimp only [ObjectCorrect]
  intro base m bound
  cases boundary with
  | ret =>
    intro exit entered
    cases rule
    · exact getCorrect _ m exit bound.loaded entered
    · exact putCorrect _ m exit bound.loaded entered
  | fallthrough =>
    intro entered _
    cases rule
    · intro a b c d read
      exact getSteps (boundary := .fallthrough) bound.loaded entered read
    · intro write _
      exact putSteps (boundary := .fallthrough) bound.loaded entered write

end Silmaril.Proofs.X86.BufferLeaf
