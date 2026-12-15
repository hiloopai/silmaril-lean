module

public import Silmaril.Machine.X86.Debuglink.Defs

public section

namespace Silmaril.Proofs.Machine.X86.Debuglink

open Silmaril.X86 (Word Reg State MState)
open Silmaril.X86.Ext Silmaril.X86.Debuglink
open Silmaril.X86.BufferLeaf (ReturnsWithAccesses)
open Silmaril.X86.MemEvent (Event extAccesses)
open Silmaril.Process (Memory)
open Silmaril.Machine.Execution (SafePrefixes)

private abbrev framed (m u : MState) : Prop :=
  m.memory.WritesWithin u.memory (scratch (sp m))

private theorem loaded_after {m u : MState} {link : Word}
    (code : Loaded m.memory m.core.rip bytes) (stack : CallStack m link)
    (frame : framed m u) : Loaded u.memory m.core.rip bytes := by
  refine (frame.fetchBytes ?_).trans code
  intro i hi
  have := stack.separate
  unfold scratch
  omega

/-- Carry the count, physical frame and ordered events along the same machine steps. -/
private structure Suffix (m : MState) (link : Word) (u mid t : MState)
    (n : Nat) (es : List Event) : Prop where
  run : Runs link n u mid
  safe : SafePrefixes (stepOpt link) (framed m) (n + 1) u
  trace : ReturnsWithAccesses link u t es

private theorem fetched {m : MState} {base : Word} {k len : Nat} {i : Instr}
    (code : Loaded m.memory base bytes) (pc : m.core.rip = base + BitVec.ofNat 64 k)
    (fits : k + len ≤ bytes.length)
    (decoded : decode ((bytes.drop k).take len) = some (i, len)) :
    fetch m.memory m.core.rip.toNat = .decoded i len := by
  have pos := (decode_length decoded).2.1
  rw [pc, code.toNat_add (by omega)]
  exact fetch_eq_decoded_iff.mpr ⟨_, code.fetchBytes_sub pos fits, decoded⟩

private theorem Suffix.prepend {m v mid t : MState} {link : Word} {n : Nat} {es : List Event}
    (tail : Suffix m link v mid t n es) (u : MState) (k len : Nat) (i : Instr)
    (code : Loaded m.memory m.core.rip bytes) (stack : CallStack m link) (frame : framed m u)
    (pc : u.core.rip = m.core.rip + BitVec.ofNat 64 k)
    (executed : exec i u.core u.memory len = .ok v.core v.memory)
    (fits : k + len ≤ bytes.length := by decide)
    (decoded : decode ((bytes.drop k).take len) = some (i, len) := by decide +kernel)
    (notRet : i ≠ .ret := by simp) :
    Suffix m link u mid t (n + 1) (extAccesses i u.core len ++ es) := by
  have loaded := loaded_after code stack frame
  have f := fetched loaded pc fits decoded
  have h : stepOpt link u = some v := by
    rw [fetch_length f] at executed
    exact stepOpt_of_loaded loaded pc fits decoded notRet executed
  exact ⟨.cons h tail.run, .cons frame h tail.safe, .next f h tail.trace⟩

private abbrev local4 := Mem.ofReg .rbp none 0xfffffffc
private abbrev local8 := Mem.ofReg .rbp none 0xfffffff8

private theorem addr4 (s : State) (next : Word) :
    local4.addr s next = s.read .rbp - 4 := by
  simp [local4, Mem.addr, Mem.ofReg, sub_eq_add_neg]

private theorem addr8 (s : State) (next : Word) :
    local8.addr s next = s.read .rbp - 8 := by
  simp [local8, Mem.addr, Mem.ofReg, sub_eq_add_neg]

private theorem load32 {mem : Memory} {a : Word} {x : BitVec 32}
    (h : HoldsLE mem a.toNat 4 (x.setWidth 64)) :
    loadN mem a 4 = some (x.setWidth 64) := by
  rw [loadN_of_holdsLE h]
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt x.isLt]

private theorem reload {s : State} {ram : Memory} {a : Mem} {dst : Reg} {p next : Word}
    {v : BitVec 32} (pc : s.rip + 3#64 = next) (addr : a.addr s next = p)
    (h : loadN ram p 4 = some (v.setWidth 64)) :
    exec (.load .d dst a) s ram 3 =
      .ok { s.write dst (v.setWidth 64) with rip := next } ram := by
  simp [exec, retire, readRM, pc, addr, Sz.bytes, h, Sz.write]

private theorem spill {s : State} {ram after : Memory} {a : Mem} {src : Reg} {p next : Word}
    {v : BitVec 32} (pc : s.rip + 3#64 = next) (addr : a.addr s next = p)
    (value : Sz.d.read s src = v) (h : storeN ram p 4 (v.setWidth 64) = some after) :
    exec (.mov .d (.mem a) src) s ram 3 = .ok { s with rip := next } after := by
  simp [exec, retire, writeRM, pc, addr, Sz.bytes, value, h]

theorem addNumbers {m : MState} {link : Word}
    (code : Loaded m.memory m.core.rip bytes) (stack : CallStack m link) :
    ∃ mid t, Runs link 9 m mid ∧ step link mid = .returned t ∧ Post m link t := by
  let base := m.core.rip
  let p := m.core.read .rsp
  let bp := m.core.read .rbp
  let x := (m.core.read .rdi).setWidth 32
  let y := (m.core.read .rsi).setWidth 32
  let saved := p - 8
  let first := saved - 4
  let second := saved - 8
  have lower := stack.lower
  have hs : saved.toNat = sp m - 8 := toNat_sub_ofNat (k := 8) (by change 8 ≤ sp m; omega) (by decide)
  have hx : first.toNat = sp m - 12 := by
    rw [show first = saved - BitVec.ofNat 64 4 from rfl, toNat_sub_ofNat (by omega) (by decide), hs]
    omega
  have hy : second.toNat = sp m - 16 := by
    rw [show second = saved - BitVec.ofNat 64 8 from rfl, toNat_sub_ofNat (by omega) (by decide), hs]
    omega

  -- Construct the three successful stores in order, using permissions alone.
  let u1 : MState := ⟨{ m.core with rip := base + 4 }, m.memory⟩
  obtain ⟨mem1, push, save⟩ := pushWord_isSome (s := u1.core) (memory := m.memory) (v := bp)
    (show m.memory.Permitted .write saved.toNat 8 from
      Memory.Permitted.sub stack.writable (by decide) (by omega) (by omega))
  rw [← leBytes_eight] at save
  change Stored m.memory mem1 saved.toNat (leBytes bp 8) at save
  obtain ⟨mem2, putX, storeX⟩ := storeN_isSome (address := first) (k := 4) (v := x.setWidth 64)
    (save.permitted (Memory.Permitted.sub stack.writable (by decide) (by omega) (by omega)))
  obtain ⟨mem3, putY, storeY⟩ := storeN_isSome (address := second) (k := 4) (v := y.setWidth 64)
    (storeX.permitted (save.permitted
      (Memory.Permitted.sub stack.writable (by decide) (by omega) (by omega))))
  have frame0 := Memory.WritesWithin.refl m.memory (scratch (sp m))
  have frame1 := frame0.step save (by simp only [length_leBytes, scratch]; omega)
  have frame2 := frame1.step storeX (by simp only [length_leBytes, scratch]; omega)
  have frame3 := frame2.step storeY (by simp only [length_leBytes, scratch]; omega)

  -- Recover the saved RBP and both spills from the last physical memory.
  have savedBP := HoldsLE.of_stored_self save
    (Memory.Permitted.sub stack.readable (by decide) (by omega) (by omega))
  have savedX := HoldsLE.of_stored_self storeX
    (save.permitted (Memory.Permitted.sub stack.readable (by decide) (by omega) (by omega)))
  have savedY := HoldsLE.of_stored_self storeY
    (storeX.permitted (save.permitted
      (Memory.Permitted.sub stack.readable (by decide) (by omega) (by omega))))
  have readBP := HoldsLE.of_stored_disjoint storeY
    (HoldsLE.of_stored_disjoint storeX savedBP (by simp only [length_leBytes]; omega))
    (by simp only [length_leBytes]; omega)
  have readX := load32 (HoldsLE.of_stored_disjoint storeY savedX (by simp only [length_leBytes]; omega))
  have readY := load32 savedY
  have slot : HoldsLE mem3 (sp m) 8 link :=
    (frame3.readBytes (by unfold scratch; omega)).trans stack.slot

  let u2 : MState := ⟨{ u1.core.write .rsp saved with rip := base + 5 }, mem1⟩
  let u3 : MState := ⟨{ u2.core.write .rbp saved with rip := base + 8 }, mem1⟩
  let u4 : MState := ⟨{ u3.core with rip := base + 11 }, mem2⟩
  let u5 : MState := ⟨{ u4.core with rip := base + 14 }, mem3⟩
  let u6 : MState := ⟨{ u5.core.write .rdx (x.setWidth 64) with rip := base + 17 }, mem3⟩
  let u7 : MState := ⟨{ u6.core.write .rax (y.setWidth 64) with rip := base + 20 }, mem3⟩
  let u8 : MState := ⟨{ u7.core.write .rax ((y + x).setWidth 64) with
    flags := addFlagsN y x, rip := base + 22 }, mem3⟩
  let u9 : MState := ⟨{ (u8.core.write .rsp p).write .rbp bp with rip := base + 23 }, mem3⟩
  let t : MState := ⟨{ u9.core.write .rsp (p + 8) with rip := link }, mem3⟩

  have loaded := loaded_after (u := u9) code stack frame3
  have decoded : decode ((bytes.drop 23).take 1) = some (.ret, 1) := by decide +kernel
  have ret : step link u9 = .returned t :=
    step_returned_ret_mk loaded rfl (by decide) decoded slot
  have terminal : Suffix m link u9 u9 t 0 (extAccesses .ret u9.core 1) := by
    refine ⟨.nil _, ?_, .ret (fetched loaded rfl (by decide) decoded) ret⟩
    intro k hk v hv
    have : k = 0 := by omega
    subst k
    cases Option.some.inj hv
    exact frame3
  have pop : Silmaril.X86.popWord u8.core mem3 = some (bp, u8.core.write .rsp p) := by
    have h := Silmaril.X86.popWord_of_readBytes (s := u8.core)
      (value := bp) (by rw [← leBytes_eight]; exact readBP)
    simpa [show u8.core.read .rsp = p - 8 from rfl] using h

  -- Fetch each instruction in the actual memory of its prestate.
  have r8 := terminal.prepend u8 22 1 (.pop .rbp) code stack frame3 rfl (by
    simp only [exec, show u8.memory = mem3 from rfl, pop, Option.map_some, retire]
    simp [u9, u8, add_assoc])
  have r7 := r8.prepend u7 20 2 (.alu .d .add (.reg .rax) .rdx) code stack frame3 rfl (by
    simp [exec, aluStep, readRM, writeRM, retire, u8, u7, u6, Sz.read, Sz.write,
      AluOp.resultN, AluOp.flagsN, add_assoc]
    rfl)
  have r6 := r7.prepend u6 17 3 (.load .d .rax local8) code stack frame3 rfl
    (reload (next := base + 20) (by simp [u6, add_assoc]) (by rw [addr8]; rfl) readY)
  have r5 := r6.prepend u5 14 3 (.load .d .rdx local4) code stack frame3 rfl
    (reload (next := base + 17) (by simp [u5, add_assoc]) (by rw [addr4]; rfl) readX)
  have r4 := r5.prepend u4 11 3 (.mov .d (.mem local8) .rsi) code stack frame2 rfl
    (spill (next := base + 14) (by simp [u4, add_assoc]) (by rw [addr8]; rfl) rfl putY)
  have r3 := r4.prepend u3 8 3 (.mov .d (.mem local4) .rdi) code stack frame1 rfl
    (spill (next := base + 11) (by simp [u3, add_assoc]) (by rw [addr4]; rfl) rfl putX)
  have r2 := r3.prepend u2 5 3 (.mov .q (.reg .rbp) .rsp) code stack frame1 rfl (by
    simp [exec, writeRM, retire, u3, u2, add_assoc])
  have r1 := r2.prepend u1 4 1 (.push .rbp) code stack frame0 rfl (by
    simp only [exec, show u1.memory = m.memory from rfl, show u1.core.read .rbp = bp from rfl,
      push, retire]
    simp [u2, u1, saved, p, add_assoc])
  have run := r1.prepend m 0 4 .endbr64 code stack frame0 (by simp) rfl

  refine ⟨u9, t, run.run, ret, {
    rip := rfl, rsp := ?_, rax := ?_, rdx := rfl, preserved := ?_, flags := rfl, fsBase := rfl,
    trace := ?_, prefixes := run.safe, frame := frame3, slot := slot, code := loaded }⟩
  · exact toNat_add_ofNat (x := p) (k := 8) stack.upper
  · change (y + x).setWidth 64 = (x + y).setWidth 64
    rw [add_comm]
  · intro r ha hd hs'
    by_cases hb : r = .rbp
    · subst r; rfl
    · simp [t, u9, u8, u7, u6, u5, u4, u3, u2, u1, ha, hd, hs', hb]
  · have events := run.trace
    simp only [extAccesses, Silmaril.X86.MemEvent.rmEv, Silmaril.X86.MemEvent.memEv,
      Silmaril.X86.MemEvent.pushEv, Silmaril.X86.MemEvent.popEv, addr4, addr8, Sz.bytes,
      List.cons_append, List.nil_append] at events
    unfold accesses
    rw [← hs, ← hx, ← hy]
    exact events

end Silmaril.Proofs.Machine.X86.Debuglink
