module

public import Silmaril.Elf.Link.Storeld.Loader.Defs

@[expose] public section

set_option autoImplicit false

namespace Silmaril.Proofs.Elf.Link.Storeld

open Silmaril.Elf.Link.Storeld
open Silmaril.X86
open Silmaril.X86.Link (Blob)
open Silmaril.Process (Memory addressLimit)
open Silmaril.Machine.Execution (run)

theorem code_loaded {im : Image} {b : Blob} {base : Word} {mem : Memory}
    {off : Nat} {code : List Byte} (resident : im.Resident b base mem)
    (listing : im.CodeAt b off code) (nonempty : 0 < code.length) :
    Ext.Loaded mem (base + BitVec.ofNat 64 off) code := by
  obtain ⟨p, hp, hx, ⟨hl, hh⟩, hb⟩ := listing
  have bound := resident.bounded p hp
  have hoff : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + off < 2 ^ 64 by omega)]
  unfold Ext.Loaded Memory.fetchBytes
  rw [hoff]
  apply Memory.readWith_eq
  · rw [Memory.Permitted, Memory.checkSpan_iff, addressLimit]
    refine ⟨by omega, by omega, fun k hk => ?_⟩
    have h := (resident.permissions p hp (off + k) (by omega) (by omega)).2.2
    simpa [Nat.add_assoc, hx] using h
  · intro k hk
    rw [Nat.add_assoc, resident.code p hp hx (off + k) (by omega) (by omega)]
    exact congrArg some (hb ⟨k, hk⟩)

private theorem split_loaded {mem : Memory} {pc : Word} {xs ys : List Byte}
    (h : Ext.Loaded mem pc (xs ++ ys)) (hx : 0 < xs.length) (hy : 0 < ys.length) :
    Ext.Loaded mem pc xs ∧ Ext.Loaded mem (pc + BitVec.ofNat 64 xs.length) ys := by
  constructor
  · have left := h.fetchBytes_sub (offset := 0) hx (by simp)
    simpa [Ext.Loaded] using left
  · have right := h.fetchBytes_sub (offset := xs.length) hy (by simp)
    unfold Ext.Loaded
    rw [h.toNat_add (by simp; omega)]
    simpa using right

private theorem step_base {m : MState} {i : Ext.Instr} {core : State} {mem : Memory}
    (loaded : Ext.Loaded m.memory m.core.rip (Ext.encode i))
    (exec : Ext.exec i m.core m.memory (Ext.encode i).length = .ok core mem) :
    Open9.step m = some ⟨core, mem⟩ := by
  refine Open9.step_of_listed (o := 0) (i := .ext8 (.base i)) loaded (by simp) (by simp) ?_ exec
  simp [Open9.decode, Open.decode, Ext8.decode]

private theorem step_jump {m : MState} (loaded : Ext.Loaded m.memory m.core.rip stubJump) :
    Open9.step m = some ⟨{ m.core with rip := m.core.read .r11 }, m.memory⟩ := by
  refine Open9.step_of_listed (o := 0) (l := 3) (i := .new (.jmpInd (.reg .r11)))
    loaded (by simp) (by decide) (by decide) ?_
  simp [Ext9.exec, Ext9.execNew, Ext.readRM, Ext.Sz.read]

private theorem immediate_extend {width off : Nat} (hw : 0 < width)
    (h : off < 2 ^ (width - 1)) :
    (BitVec.ofNat width off).signExtend 64 = BitVec.ofNat 64 off := by
  have hpow : 2 ^ width = 2 ^ (width - 1) * 2 := by
    rw [← Nat.pow_succ, show (width - 1).succ = width by omega]
  simp only [BitVec.signExtend, BitVec.toInt_ofNat']
  rw [Int.bmod_eq_of_le, BitVec.ofInt_natCast]
  · omega
  · omega

private theorem disp_address {im : Image} {file : Blob} {base : Word} {s : Stub}
    (valid : s.Valid im file) :
    base + BitVec.ofNat 64 s.offset + 7 + s.disp.signExtend 64 =
      base + BitVec.ofNat 64 (im.slotAddr s.imported.slot) := by
  have h := congrArg (BitVec.ofInt 64) valid.displacement
  simp only [BitVec.ofInt_add, BitVec.ofInt_natCast, BitVec.signExtend] at h ⊢
  rw [← h]
  change base + _ + BitVec.ofInt 64 7 + _ = _
  simp only [BitVec.add_assoc]

private theorem step_mov {s : Stub} {m : MState} {addr target : Word}
    (code : Ext.Loaded m.memory m.core.rip (Ext.encode s.movInstr))
    (address : m.core.rip + 7#64 + s.disp.signExtend 64 = addr)
    (slot : Ext.loadN m.memory addr 8 = some target) :
    Open9.step m = some ⟨{ m.core.write .r11 target with rip := m.core.rip + 7 }, m.memory⟩ := by
  apply step_base code
  change Ext.exec s.movInstr m.core m.memory 7 = _
  simp [Stub.movInstr, Ext.exec, Ext.readRM, Ext.Mem.addr, Ext.Mem.ofRip,
    Ext.Sz.write, Ext.Sz.bytes, Ext.retire]
  rw [address, slot]
  rfl

private theorem step_add {s : Stub} {m : MState} {target : Word}
    (code : Ext.Loaded m.memory m.core.rip (Ext.encode s.addInstr))
    (immediate : s.imported.offset < (if s.shortAdd then 2 ^ 7 else 2 ^ 31))
    (r11 : m.core.read .r11 = target) :
    Open9.step m = some ⟨{ m.core.write .r11 (target + BitVec.ofNat 64 s.imported.offset) with
      rip := m.core.rip + BitVec.ofNat 64 (Ext.encode s.addInstr).length
      flags := Ext.addFlagsN target (BitVec.ofNat 64 s.imported.offset) }, m.memory⟩ := by
  apply step_base code
  by_cases short : s.shortAdd = true
  · simp only [short, ↓reduceIte] at immediate
    have imm := immediate_extend (width := 8) (by decide) immediate
    simp [Stub.addInstr, short, Ext.exec, Ext.aluStep, Ext.readRM, Ext.writeRM, Ext.Sz.read,
      Ext.Sz.write, Ext.AluOp.resultN, Ext.AluOp.flagsN, Ext.retire, r11, imm]
    rfl
  · simp only [short] at immediate
    have imm := immediate_extend (width := 32) (by decide) immediate
    simp [Stub.addInstr, short, Ext.exec, Ext.aluStep, Ext.readRM, Ext.writeRM, Ext.Sz.read,
      Ext.Sz.write, Ext.AluOp.resultN, Ext.AluOp.flagsN, Ext.retire, r11, imm]
    rfl

theorem stub_run {c : Closure} {i j : c.Index} {s : Stub} {m : MState}
    (image : StoreldResident c m) (hs : s.Valid (c.node i).image (c.node i).file)
    (edge : c.resolve i s.imported.slot = some j)
    (pc : m.core.rip = (c.node i).base + BitVec.ofNat 64 s.offset) :
    run Open9.step s.steps m = some (s.result (c.node j).base m) := by
  have bytes := code_loaded (image.images i) hs.code
    (by simp [Stub.bytes, stubJump]; omega)
  rw [← pc] at bytes
  have lengthMov : (Ext.encode s.movInstr).length = 7 := rfl
  rw [Stub.bytes, List.append_assoc] at bytes
  obtain ⟨mov, rest⟩ := split_loaded bytes
    (by rw [lengthMov]; decide) (by simp [stubJump])
  let target := (c.node j).base
  let moved : MState := ⟨{ m.core.write .r11 target with rip := m.core.rip + 7 }, m.memory⟩
  have step1 : Open9.step m = some moved := by
    apply step_mov mov (addr := c.slotAddress i s.imported.slot)
    · rw [pc]
      exact disp_address hs
    · simp only [Ext.loadN, image.slot i _ j edge, Option.map_some, Ext.leValue_leBytes]
      rw [Nat.mod_eq_of_lt (show (c.node j).base.toNat < 2 ^ (8 * 8) from BitVec.isLt _)]
      simp [target]
  rw [lengthMov] at rest
  change Ext.Loaded moved.memory moved.core.rip (s.addBytes ++ stubJump) at rest
  by_cases noAdd : s.imported.offset = 0
  · simp only [Stub.addBytes, noAdd, ↓reduceIte, List.nil_append] at rest
    have jump := step_jump rest
    rw [show s.steps = 2 by simp [Stub.steps, noAdd]]
    simp only [Silmaril.Machine.Execution.run_succ, step1, Option.bind_some, jump,
      Silmaril.Machine.Execution.run_zero, Option.some.injEq]
    simp [Stub.result, noAdd, moved, target]
  · simp only [Stub.addBytes, noAdd, ↓reduceIte] at rest
    obtain ⟨add, jmp⟩ := split_loaded rest
      (by unfold Stub.addInstr; split
          · change 0 < 4; decide
          · change 0 < 7; decide) (by decide)
    let added : MState := ⟨{ moved.core.write .r11 (target + BitVec.ofNat 64 s.imported.offset) with
      rip := moved.core.rip + BitVec.ofNat 64 (Ext.encode s.addInstr).length
      flags := Ext.addFlagsN target (BitVec.ofNat 64 s.imported.offset) }, m.memory⟩
    have step2 : Open9.step moved = some added :=
      step_add add hs.immediate (by simp [moved, State.read, State.write])
    change Ext.Loaded added.memory added.core.rip stubJump at jmp
    have jump := step_jump jmp
    rw [show s.steps = 3 by simp [Stub.steps, noAdd]]
    simp only [Silmaril.Machine.Execution.run_succ, step1, Option.bind_some, step2, jump,
      Silmaril.Machine.Execution.run_zero, Option.some.injEq]
    simp [Stub.result, noAdd, added, moved, target, State.read, State.write,
      Silmaril.Machine.RegisterFile.write]

end Silmaril.Proofs.Elf.Link.Storeld
