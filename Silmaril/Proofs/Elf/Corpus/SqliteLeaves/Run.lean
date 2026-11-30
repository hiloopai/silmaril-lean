module

public import Silmaril.Elf.Corpus.SqliteLeaves.Defs
import Init.Omega

public section

namespace Silmaril.Elf.Corpus.SqliteLeaves

open Silmaril.X86 (Byte Word State MState popWord wordOfBytes?_encodeWords)
open Silmaril.X86.Ext
open Silmaril.Machine.LittleEndian (encodeWords)
open Silmaril.X86.Link (Blob)
open Silmaril.Elf.Link.DynElf (blobRead)

private theorem return_step {exit base : Word} {bytes : List Byte} {m : MState}
    {off : Nat} (loaded : Loaded m.memory base bytes)
    (rip : m.core.rip = base + BitVec.ofNat 64 off)
    (fits : off + 1 ≤ bytes.length)
    (decoded : decode ((bytes.drop off).take 1) = some (.ret, 1))
    (slot : m.memory.readBytes (m.core.read .rsp).toNat 8 = some (encodeWords [exit])) :
    step exit m = .returned ⟨{ m.core.write .rsp (m.core.read .rsp + 8#64) with rip := exit },
      m.memory⟩ := by
  refine step_returned_of_loaded (exit := exit) loaded rip fits decoded ?_ rfl
  simp [exec, popWord, slot]

private theorem mov_ret {exit base : Word} {bytes : List Byte} {m : MState}
    {value : BitVec 32}
    (loaded : Loaded m.memory base bytes) (rip : m.core.rip = base)
    (fits : 6 ≤ bytes.length)
    (mov : decode (bytes.take 5) = some (.movI32 .rax value, 5))
    (ret : decode ((bytes.drop 5).take 1) = some (.ret, 1))
    (slot : m.memory.readBytes (m.core.read .rsp).toNat 8 = some (encodeWords [exit])) :
    Returns exit m
      ⟨{ ((m.core.write .rax (value.setWidth 64)).write .rsp (m.core.read .rsp + 8#64))
        with rip := exit }, m.memory⟩ := by
  let mid : MState := ⟨{ m.core.write .rax (value.setWidth 64) with rip := base + 5#64 }, m.memory⟩
  have len : (Instr.movI32 .rax value).length = 5 := (decode_length mov).1.symm
  have hmov : stepOpt exit m = some mid := by
    apply stepOpt_of_loaded (offset := 0) (len := 5) loaded (by simpa using rip)
      (by omega) mov (by simp)
    simp [exec, len, rip, Sz.write, retire]
  have hrs : mid.core.read .rsp = m.core.read .rsp := by simp [mid]
  have hret := return_step (m := mid) loaded rfl fits ret (by rw [hrs]; exact slot)
  rw [hrs] at hret
  exact Returns.intro (Runs.one hmov) hret

private def leaRoundup : Instr := .lea .d .rax (Mem.ofReg .rdi none 7)
private def andRoundup : Instr := .aluI8 .d .and (.reg .rax) 0xf8

-- Closed decoder correspondence, including actual instruction boundaries.
private theorem decode_lea :
    decode (Entry.memRoundup.code.take 3) = some (leaRoundup, 3) := by decide +kernel
private theorem decode_and :
    decode ((Entry.memRoundup.code.drop 3).take 3) = some (andRoundup, 3) := by decide +kernel

-- Symbolic projection of decoded instructions, including upper-half zeroing.
private theorem lea_value (x : Word) :
    (x + 7#64).setWidth 32 = x.setWidth 32 + 7#32 :=
  BitVec.setWidth_add x 7#64 (by decide +kernel)

theorem normalize_roundup (x : BitVec 32) :
    (RoundupExpr.mk 7 0xfffffff8).eval x = roundup8 x := by
  change (x + 7#32) &&& 0xfffffff8#32 = ((x + 7#32) >>> 3) <<< 3
  have mask : 0xfffffff8#32 = ((BitVec.allOnes 32 >>> 3) <<< 3) := by decide +kernel
  rw [mask]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases low : i < 3
  · simp [low]
  · have index : 3 + (i - 3) = i := by omega
    simp only [index, BitVec.getLsbD_allOnes, hi, low, decide_true, decide_false,
      Bool.not_false, Bool.true_and, Bool.and_true]

private theorem exec_lea (s : State) (memory : Silmaril.Process.Memory) :
    exec leaRoundup s memory =
      .ok { s.write .rax (((s.read .rdi).setWidth 32 + 7#32).setWidth 64)
        with rip := s.rip + 3#64 } memory := by
  change exec leaRoundup s memory 3 = _
  simp [exec, leaRoundup, Mem.addr, Mem.ofReg, Sz.write, retire, lea_value]

private theorem exec_and (s : State) (memory : Silmaril.Process.Memory) :
    exec andRoundup s memory =
      .ok { s.write .rax (((s.read .rax).setWidth 32 &&& 0xfffffff8#32).setWidth 64) with
        rip := s.rip + 3#64
        flags := logicFlagsN ((s.read .rax).setWidth 32 &&& 0xfffffff8#32) } memory := by
  change exec andRoundup s memory 3 = _
  rfl

private theorem roundup_ret {exit base : Word} {m : MState}
    (loaded : Loaded m.memory base Entry.memRoundup.code) (rip : m.core.rip = base)
    (slot : m.memory.readBytes (m.core.read .rsp).toNat 8 = some (encodeWords [exit])) :
    Returns exit m (Entry.memRoundup.final m exit) := by
  let x := (m.core.read .rdi).setWidth 32
  let afterLea : MState := ⟨{ m.core.write .rax ((x + 7#32).setWidth 64)
    with rip := base + 3#64 }, m.memory⟩
  let afterAnd : MState := ⟨{ m.core.write .rax ((roundup8 x).setWidth 64)
    with rip := base + 6#64, flags := logicFlagsN (roundup8 x) }, m.memory⟩
  have first : stepOpt exit m = some afterLea := by
    apply stepOpt_of_loaded (offset := 0) (len := 3) loaded (by simpa using rip)
      (by decide +kernel) decode_lea (by simp [leaRoundup])
    simpa [afterLea, x, rip] using exec_lea m.core m.memory
  have second : stepOpt exit afterLea = some afterAnd := by
    apply stepOpt_of_loaded (m := afterLea) (offset := 3) (len := 3) loaded rfl (by decide +kernel) decode_and
      (by simp [andRoundup])
    have eax : (afterLea.core.read .rax).setWidth 32 = x + 7#32 := by
      have reg : afterLea.core.read .rax = (x + 7#32).setWidth 64 := by simp [afterLea]
      rw [reg]
      simp
    have value : (x + 7#32) &&& 0xfffffff8#32 = roundup8 x := normalize_roundup x
    rw [exec_and, eax, value]
    simp [afterLea, State.write, BitVec.add_assoc]
  have decoded : decode ((Entry.memRoundup.code.drop 6).take 1) = some (.ret, 1) := by
    decide +kernel
  have hrs : afterAnd.core.read .rsp = m.core.read .rsp := by simp [afterAnd]
  have last := return_step (m := afterAnd) loaded rfl (by decide +kernel) decoded (by rw [hrs]; exact slot)
  rw [hrs] at last
  exact Returns.intro (Runs.cons first (Runs.one second)) last

theorem template_sound (e : Entry) {exit base : Word} {m : MState}
    (located : Loaded m.memory base e.code) (rip : m.core.rip = base)
    (call : CallReady m exit) : Returns exit m (e.final m exit) := by
  cases e with
  | versionNumber =>
    exact mov_ret (value := 3054001) located rip (by decide +kernel) (by decide +kernel)
      (by decide +kernel) call.returnSlot
  | threadsafe =>
    exact mov_ret (value := 1) located rip (by decide +kernel) (by decide +kernel)
      (by decide +kernel) call.returnSlot
  | memRoundup => exact roundup_ret located rip call.returnSlot

theorem signed_roundup (x : BitVec 32) (h : x.toNat ≤ 2147483640) :
    (roundup8 x).toInt = (8 * ((x.toNat + 7) / 8) : Nat) := by
  have value : (roundup8 x).toNat = 8 * ((x.toNat + 7) / 8) := by
    simp only [roundup8, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_add,
      BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    change (((x.toNat + 7) % 4294967296) / 8 * 8) % 4294967296 = _
    omega
  rw [BitVec.toInt_eq_toNat_of_lt, value]
  rw [value]
  change 2 * (8 * ((x.toNat + 7) / 8)) < 4294967296
  omega

private theorem valueLE_injective {a b : List Byte} (len : a.length = b.length)
    (value : Blob.valueLE a = Blob.valueLE b) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      have hx := x.isLt
      have hy := y.isLt
      simp only [Blob.valueLE] at value
      have head : x = y := BitVec.eq_of_toNat_eq (by omega)
      have tail : Blob.valueLE xs = Blob.valueLE ys := by omega
      exact congrArg₂ List.cons head (ih (by simpa using len) tail)

theorem replay_sound {file : Blob} {p : Profile} {e : Entry} {off : Nat} {base exit : Word}
    {m : MState} (row : Candidate) (code : List Byte)
    (accepted : accepts p e row code = true)
    (fileEntry : FileEntry file p e base.toNat off)
    (mapped : MappedFromFile file off code.length m (base + BitVec.ofNat 64 (e.address p)))
    (rip : m.core.rip = base + BitVec.ofNat 64 (e.address p))
    (call : CallReady m exit) : Returns exit m (e.final m exit) := by
  have eq : code = e.code := (of_decide_eq_true accepted).2
  subst code
  obtain ⟨fetched, len, read, loaded⟩ := mapped
  rw [fileEntry.2, Option.some.injEq] at read
  have eq : fetched = e.code := valueLE_injective len read.symm
  exact template_sound e (eq ▸ loaded) rip call

end Silmaril.Elf.Corpus.SqliteLeaves
