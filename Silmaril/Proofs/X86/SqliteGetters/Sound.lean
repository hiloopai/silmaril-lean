module

public import Silmaril.X86.SqliteGetters.Defs

public section

namespace Silmaril.Proofs.X86.SqliteGetters

open Silmaril.X86 (MState State Word Byte Flags AluOp)
open Silmaril.X86.Ext
open Silmaril.X86.PureLeaf (CallReady)
open Silmaril.X86.MemEvent (Event extAccesses memEv rmEv popEv)
open Silmaril.X86.BufferLeaf (ReturnsWithAccesses returnCore)
open Silmaril.X86.SqliteGetters

private theorem fetched {body : Body} {offset length : Nat} {i : Instr} {base : Word}
    {m : MState} (h : At body offset length i) (loaded : Loaded m.memory base body.bytes)
    (pc : m.core.rip = atBias base offset) :
    fetch m.memory m.core.rip.toNat = .decoded i length := by
  have pos := (decode_length h.decoded).2.1
  rw [pc, atBias, loaded.toNat_add (by have := h.fits; omega)]
  exact fetch_eq_decoded_iff.mpr ⟨_, loaded.fetchBytes_sub pos h.fits, h.decoded⟩

private theorem advance {body : Body} {offset length : Nat} {i : Instr} {base exit : Word}
    {m mid final : MState} {first later : List Event} (h : At body offset length i)
    (loaded : Loaded m.memory base body.bytes) (pc : m.core.rip = atBias base offset)
    (step : stepOpt exit m = some mid) (access : extAccesses i m.core length = first)
    (tail : ReturnsWithAccesses exit mid final later) :
    ReturnsWithAccesses exit m final (first ++ later) := by
  rw [← access]
  exact .next (fetched h loaded pc) step tail

private theorem returnAfterWrite {body : Body} {offset : Nat} {base exit value pc : Word}
    {m : MState} {flags : Flags} (h : At body offset 1 .ret)
    (loaded : Loaded m.memory base body.bytes) (whereAt : pc = atBias base offset)
    (abi : CallReady m exit) :
    ReturnsWithAccesses exit ⟨{ m.core.write .rax value with rip := pc, flags }, m.memory⟩
      (Final m exit value flags) [returnRead m] := by
  let mid : MState := ⟨{ m.core.write .rax value with rip := pc, flags }, m.memory⟩
  have slot : HoldsLE mid.memory (mid.core.read .rsp).toNat 8 exit := by
    simpa [mid, HoldsLE, leBytes_eight] using abi.returnSlot
  have ret := step_returned_ret_mk (m := mid) loaded whereAt h.fits h.decoded slot
  simpa [mid, Final, returnCore, extAccesses, popEv, returnRead, State.write, State.read,
    Silmaril.Machine.RegisterFile.write] using
    ReturnsWithAccesses.ret (fetched (m := mid) h loaded whereAt) ret

private theorem qwordPath {body : Body} {offset length address : Nat} {operand : Mem}
    {base exit value pc : Word} {m : MState} {flags : Flags}
    (load : At body offset length (.load .q .rax operand))
    (ret : At body (offset + length) 1 .ret) (loaded : Loaded m.memory base body.bytes)
    (start : pc = atBias base offset) (abi : CallReady m exit)
    (ea : (operand.addr { m.core with rip := pc, flags } (atBias base (offset + length))).toNat = address)
    (held : HoldsLE m.memory address 8 value) :
    ReturnsWithAccesses exit ⟨{ m.core with rip := pc, flags }, m.memory⟩
      (Final m exit value flags) [⟨.load, address, 8, false⟩, returnRead m] := by
  let before : MState := ⟨{ m.core with rip := pc, flags }, m.memory⟩
  have retired := stepOpt_load_mk (exit := exit) (m := before) loaded start load.fits load.decoded
    ea rfl held (result := value) (by simp [Sz.bytes, Nat.mod_eq_of_lt value.isLt])
  have access : extAccesses (.load .q .rax operand) before.core length =
      [⟨.load, address, 8, false⟩] := by
    simpa [extAccesses, memEv, Sz.bytes, before, start, atBias, rip_advance base rfl] using ea
  exact advance (m := before) load loaded start retired access (returnAfterWrite (m := m) ret loaded rfl abi)

private theorem bytePath {body : Body} {base exit field pc : Word} {m : MState} {flags : Flags}
    (load : At body 5 4 Guard.strErrcode.loadOp) (ret : At body 9 1 .ret)
    (loaded : Loaded m.memory base body.bytes) (start : pc = atBias base 5)
    (abi : CallReady m exit) (fits : (m.core.read .rdi).toNat + 28 + 1 ≤ 2 ^ 47)
    (held : HoldsLE m.memory ((m.core.read .rdi).toNat + 28) 1 field) :
    ReturnsWithAccesses exit ⟨{ m.core with rip := pc, flags }, m.memory⟩
      (Final m exit ((field.setWidth 8).setWidth 64) flags)
      [⟨.load, (m.core.read .rdi).toNat + 28, 1, false⟩, returnRead m] := by
  let before : MState := ⟨{ m.core with rip := pc, flags }, m.memory⟩
  let operand := Mem.ofReg .rdi none 28
  have ea (next : Word) : (operand.addr before.core next).toNat = (m.core.read .rdi).toNat + 28 := by
    simpa [operand, before, Mem.addr, Mem.ofReg] using
      (toNat_add_ofNat (x := m.core.read .rdi) (k := 28) (by omega))
  have retired := stepOpt_movx_mem_mk (exit := exit) (m := before) loaded start load.fits
    (show decode ((body.bytes.drop 5).take 4) = some (.movx false .d .b .rax (.mem operand), 4)
      from load.decoded) (ea _) rfl held (result := (field.setWidth 8).setWidth 64)
    (by
      change (((BitVec.ofNat 64 (field.toNat % 256)).setWidth 8).setWidth 32).setWidth 64 =
        (field.setWidth 8).setWidth 64
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega)
  have access : extAccesses Guard.strErrcode.loadOp before.core 4 =
      [⟨.load, (m.core.read .rdi).toNat + 28, 1, false⟩] := by
    simpa [Guard.loadOp, extAccesses, rmEv, memEv, Narrow.bytes, operand] using ea (before.core.rip + 4)
  exact advance (m := before) load loaded start retired access (returnAfterWrite (m := m) ret loaded rfl abi)

private theorem nullPath {body : Body} {offset : Nat} {base exit pc : Word} {m : MState} {g : Guard}
    (value : At body offset g.nullLength g.nullOp) (ret : At body (offset + g.nullLength) 1 .ret)
    (loaded : Loaded m.memory base body.bytes) (start : pc = atBias base offset)
    (abi : CallReady m exit) (isNull : m.core.read .rdi = 0) :
    ReturnsWithAccesses exit ⟨{ m.core with rip := pc, flags := logicFlagsN (m.core.read .rdi) }, m.memory⟩
      (Final m exit (g.result 0 0) (g.flags 0)) [returnRead m] := by
  cases g with
  | dbHandle =>
    let before : MState := ⟨{ m.core with rip := pc, flags := logicFlagsN (m.core.read .rdi) }, m.memory⟩
    have retired := stepOpt_alu_reg_mk (exit := exit) (m := before) loaded start value.fits
      (show decode ((body.bytes.drop offset).take 2) = some (.alu .d .xor (.reg .rax) .rax, 2)
        from value.decoded) (by decide) (result := 0) (by simp only [AluOp.resultN]; erw [BitVec.xor_self]; rfl)
    have fl : AluOp.flagsN .xor (Sz.d.read before.core .rax) (Sz.d.read before.core .rax) = logicFlagsN (0#32) := by
      simp only [AluOp.flagsN]
      erw [BitVec.xor_self]
      rfl
    rw [fl] at retired
    exact advance (m := before) value loaded start retired (first := []) rfl
      (returnAfterWrite (m := m) ret loaded rfl abi)
  | strErrcode =>
    let before : MState := ⟨{ m.core with rip := pc, flags := logicFlagsN (m.core.read .rdi) }, m.memory⟩
    have retired : stepOpt exit before = some
        ⟨{ m.core.write .rax 7 with
          rip := atBias base (offset + 5)
          flags := logicFlagsN (m.core.read .rdi) }, m.memory⟩ := by
      refine stepOpt_of_loaded loaded start value.fits value.decoded (by decide) ?_
      have len : (Instr.movI32 .rax 7).length = 5 := (decode_length value.decoded).1.symm
      simp only [Guard.nullOp, exec, len, retire, Sz.write, before, start, atBias, rip_advance base rfl, State.write]
      rfl
    have run := advance (m := before) value loaded start retired (first := []) rfl
      (returnAfterWrite (m := m) ret loaded rfl abi)
    simpa [before, Guard.result, Guard.flags, isNull] using run

theorem guardSound {body : Body} {g : Guard} {rel : BitVec 8} {nullOffset : Nat}
    (enc : GuardEncoding g body rel nullOffset) : GuardCorrect g body := by
  intro bias m exit field mapped abi readable
  let base := atBias bias body.address
  let arg := m.core.read .rdi
  let tested : MState := ⟨{ m.core with rip := atBias base 3, flags := logicFlagsN arg }, m.memory⟩
  have test : stepOpt exit m = some tested := by
    refine stepOpt_of_loaded mapped.loaded (offset := 0) (by simpa [atBias] using mapped.rip)
      enc.test.fits enc.test.decoded (by decide) ?_
    have len : (Instr.test .q (.reg .rdi) .rdi).length = 3 := (decode_length enc.test.decoded).1.symm
    simp [exec, len, retire, readRM, Sz.read, arg, atBias, mapped.rip, base]
    erw [BitVec.and_self]
  have entry : m.core.rip = atBias base 0 := by simpa [atBias, base] using mapped.rip
  refine advance enc.test mapped.loaded entry test (first := []) rfl ?_
  by_cases h : m.core.read .rdi = 0#64
  · have branch := stepOpt_jcc8_mk (exit := exit) (m := tested) mapped.loaded rfl enc.branch.fits
      enc.branch.decoded (taken := true) (by simp [tested, Cond.eval, logicFlagsN, isZeroN, arg, h])
      (target := atBias base nullOffset) (by rw [BitVec.add_assoc, enc.target]; rfl)
    have tail := nullPath enc.nullValue enc.nullRet mapped.loaded (pc := atBias base nullOffset) rfl abi h
    have run := advance (m := tested) enc.branch mapped.loaded rfl branch (first := []) rfl tail
    have accesses : g.accesses m = [returnRead m] := ite_eq_left h
    have result : g.result (m.core.read .rdi) field = g.result 0 0 := by
      rw [h]
      cases g <;> rfl
    change ReturnsWithAccesses exit tested (Final m exit (g.result (m.core.read .rdi) field) _) (g.accesses m)
    rw [accesses, result, h]
    exact run
  · have branch := stepOpt_jcc8_mk (exit := exit) (m := tested) mapped.loaded rfl enc.branch.fits
      enc.branch.decoded (taken := false) (by simp [tested, Cond.eval, logicFlagsN, isZeroN, arg, h])
      (target := atBias base 5) rfl
    have accesses : g.accesses m = [⟨.load, arg.toNat + g.offset, g.width, false⟩, returnRead m] :=
      ite_eq_right h
    change ReturnsWithAccesses exit tested _ (g.accesses m)
    rw [accesses]
    refine advance (m := tested) enc.branch mapped.loaded rfl branch (first := []) rfl ?_
    obtain ⟨fits, held⟩ := readable h
    cases g with
    | dbHandle =>
      have ea (s : State) (next : Word) : (Mem.ofReg .rdi none 0).addr s next = s.read .rdi := by
        simp [Mem.addr, Mem.ofReg]
      have tail := qwordPath (offset := 5) enc.load enc.loadRet mapped.loaded
        (pc := atBias base 5) (flags := logicFlagsN arg) rfl abi (by rw [ea]; rfl) held
      simpa [tested, arg, Guard.result, Guard.flags, Guard.width, Guard.offset, h] using tail
    | strErrcode =>
      have tail := bytePath enc.load enc.loadRet mapped.loaded (pc := atBias base 5) (flags := logicFlagsN arg) rfl abi fits held
      simpa [tested, arg, Guard.result, Guard.flags, Guard.width, Guard.offset, h] using tail

private theorem leaReturn {body : Body} {length : Nat} {operand : Mem} {bias exit value : Word}
    {m : MState} (lea : At body 0 length (.lea .q .rax operand)) (ret : At body length 1 .ret)
    (mapped : Mapped body bias m) (abi : CallReady m exit)
    (ea : operand.addr m.core (atBias (atBias bias body.address) length) = value) :
    ReturnsWithAccesses exit m (Final m exit value m.core.flags) [returnRead m] := by
  let base := atBias bias body.address
  have start : m.core.rip = atBias base 0 := by simpa [atBias, base] using mapped.rip
  have retired : stepOpt exit m = some ⟨{ m.core.write .rax value with rip := atBias base length }, m.memory⟩ := by
    refine stepOpt_of_loaded mapped.loaded start lea.fits lea.decoded (by simp) ?_
    have len : (Instr.lea .q .rax operand).length = length := (decode_length lea.decoded).1.symm
    change operand.addr m.core (atBias bias body.address + BitVec.ofNat 64 length) = value at ea
    simp only [exec, len, retire, Sz.write, mapped.rip, ea]
    rfl
  exact advance lea mapped.loaded start retired (first := []) rfl (returnAfterWrite ret mapped.loaded rfl abi)

theorem pagerSound {body : Body} {member : Nat} {disp : BitVec 32}
    (lea : At body 0 4 (.lea .q .rax (Mem.ofReg .rdi none disp))) (ret : At body 4 1 .ret)
    (offset : disp.signExtend 64 = BitVec.ofNat 64 member) : PagerCorrect member body := by
  intro bias m exit mapped abi _ _
  exact leaReturn lea ret mapped abi (by simp [Mem.addr, Mem.ofReg, atBias, offset])

private theorem ripOperand {body : Body} {address : Nat} {disp : BitVec 32}
    (offset : BitVec.ofNat 64 body.address + 7#64 + disp.signExtend 64 = BitVec.ofNat 64 address)
    (bias : Word) (s : State) :
    (Mem.ofRip disp).addr s (atBias (atBias bias body.address) 7) = atBias bias address := by
  simpa [Mem.addr, Mem.ofRip, atBias, BitVec.add_assoc] using congrArg (bias + ·) offset

theorem sourceIdSound {body : Body} {address : Nat} {bytes : List Byte} {disp : BitVec 32}
    (lea : At body 0 7 (.lea .q .rax (Mem.ofRip disp))) (ret : At body 7 1 .ret)
    (offset : BitVec.ofNat 64 body.address + 7#64 + disp.signExtend 64 = BitVec.ofNat 64 address) :
    SourceIdCorrect address bytes body := by
  intro bias m exit mapped abi _
  exact leaReturn lea ret mapped abi (ripOperand offset bias m.core)

theorem libversionSound {body : Body} {slot address : Nat} {bytes : List Byte} {disp : BitVec 32}
    (load : At body 0 7 (.load .q .rax (Mem.ofRip disp))) (ret : At body 7 1 .ret)
    (offset : BitVec.ofNat 64 body.address + 7#64 + disp.signExtend 64 = BitVec.ofNat 64 slot) :
    LibversionCorrect slot address bytes body := by
  intro bias m exit mapped abi bound _
  have ea (s : State) : ((Mem.ofRip disp).addr s (atBias (atBias bias body.address) 7)).toNat =
      bias.toNat + slot := by
    rw [ripOperand offset]
    exact toNat_add_ofNat (by have := bound.1; omega)
  have path := qwordPath (offset := 0) load ret mapped.loaded (pc := m.core.rip) (by simpa [atBias] using mapped.rip)
    abi (ea _) bound.2 (flags := m.core.flags)
  simpa using path

end Silmaril.Proofs.X86.SqliteGetters
