module

public import Silmaril.Elf.Corpus.SqliteDiagnosticB.Defs
import Silmaril.X86.Open9.Thms
import Silmaril.X86.Ext.SymExec
import Init.Omega
public meta import Lean.Elab.Tactic
public meta import Lean.Elab.Tactic.Basic

/-! These closed-symbol certificates use the landed Open9 listing law and the
pure-leaf first-return trace. Each edge checks decoding and exact execution. -/

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteDiagnosticB

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

open Silmaril.Elf.Corpus.SqliteDiagnosticB
open Silmaril.X86
open Silmaril.X86.PureLeaf (FunctionObject EntryMapped CallReady finishRegisters)
open Silmaril.X86.PureLeaf.CFG (FirstReturn IsReturn nearRet)
open Silmaril.X86.MemEvent (ext9Accesses)

private def base (f : FunctionObject) (bias : Nat) : Word :=
  BitVec.ofNat 64 (f.atBias bias).base

private theorem loaded {f : FunctionObject} {bias : Nat} {m : MState}
    (mapped : EntryMapped f bias m) : Ext.Loaded m.memory (base f bias) f.body := by
  have span := mapped.loaded 0 f.body.length (by simp [FunctionObject.atBias])
  have address : (base f bias).toNat = (f.atBias bias).base := by
    unfold base
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := mapped.fits; omega)]
  simpa [Ext.Loaded, address, FunctionObject.atBias] using span

private theorem fetch {f : FunctionObject} {b : Word} {m : MState} {off len : Nat}
    (image : Ext.Loaded m.memory b f.body) (pc : m.core.rip = b + BitVec.ofNat 64 off)
    (pos : 0 < len) (fit : off + len ≤ f.body.length) :
    m.memory.fetchBytes m.core.rip.toNat len = some ((f.body.drop off).take len) := by
  rw [pc, Ext.Loaded.toNat_add image (offset := off) (by omega)]
  exact image.fetchBytes_sub pos fit

private theorem next {f : FunctionObject} {b exit : Word} {initial final : MState}
    {slot n off len : Nat} {i : Ext9.Instr} {s t : State}
    (image : Ext.Loaded initial.memory b f.body)
    (pc : s.rip = b + BitVec.ofNat 64 off)
    (pos : 0 < len) (fit : off + len ≤ f.body.length)
    (dec : Open9.decode ((f.body.drop off).take len) = some (i, len))
    (nr : ¬ IsReturn i) (access : ext9Accesses i s len = [])
    (exec : Ext9.exec i s initial.memory len = .ok t initial.memory)
    (tail : FirstReturn exit slot n ⟨t, initial.memory⟩ final) :
    FirstReturn exit slot (n + 1) ⟨s, initial.memory⟩ final :=
  .next (fetch image pc pos fit) dec nr access (Open9.step_of_listed image pc fit dec exec) tail

private theorem ret {f : FunctionObject} {b exit : Word} {initial : MState}
    {s : State} {off : Nat}
    (image : Ext.Loaded initial.memory b f.body)
    (pc : s.rip = b + BitVec.ofNat 64 off) (fit : off + 1 ≤ f.body.length)
    (dec : Open9.decode ((f.body.drop off).take 1) = some (nearRet, 1))
    (call : CallReady initial exit) (rsp : s.read .rsp = initial.core.read .rsp) :
    FirstReturn exit (initial.core.read .rsp).toNat 0 ⟨s, initial.memory⟩
      (finishRegisters initial exit s) := by
  have slot : initial.memory.readBytes (s.read .rsp).toNat 8 =
      some (Silmaril.Machine.LittleEndian.encodeWords [exit]) := by
    rw [rsp]
    exact call.returnSlot
  have popped : popWord s initial.memory = some
      (exit, s.write .rsp (s.read .rsp + 8#64)) := by
    simp [popWord, slot]
  refine .ret (fetch image pc (by decide) fit) dec (by rw [← rsp]; rfl)
    (Open9.step_of_listed image pc fit dec ?_) rfl
  simp only [nearRet, Ext9.exec, Ext8.exec, Ext.exec, popped]
  rw [rsp]

private theorem testSign {n : Nat} (x : BitVec n) :
    Ext.Cond.eval (Ext.logicFlagsN (x &&& x)) .ns = some (!x.msb) := by
  simp [Ext.Cond.eval, Ext.logicFlagsN, Ext.kNot]

private theorem negOverflow (x : BitVec 32) :
    Ext.subOverflowN 0 x = (x == 0x80000000#32) := by
  change ((0#32 ^^^ x) &&& (0#32 ^^^ (0#32 - x))).msb = _
  simp only [BitVec.zero_xor, BitVec.zero_sub, BitVec.msb_and]
  simp only [BitVec.msb_eq_decide, BitVec.toNat_neg, Nat.reduceSub, Nat.reducePow]
  by_cases h : x.toNat = 2147483648
  · have hx : x = 0x80000000#32 := BitVec.toNat_inj.mp h
    subst x
    decide
  · have hn : (x == 0x80000000#32) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro hx
      exact h (congrArg BitVec.toNat hx)
    rw [hn]
    have bound := x.isLt
    by_cases sign : 2147483648 ≤ x.toNat
    · have negSmall : ¬2147483648 ≤ (4294967296 - x.toNat) % 4294967296 := by omega
      simp [negSmall]
    · simp [sign]

private theorem absClangEval (x : BitVec 32) :
    (if (x &&& x).msb = false then x
     else if Ext.subOverflowN 0#32 x = false then 0#32 - x else 0x7fffffff#32) = absEval x := by
  have overflow : Ext.subOverflowN 0#32 x = (x == 0x80000000#32) := negOverflow x
  rw [overflow]
  have minSign : (0x80000000#32).msb = true := by decide
  cases sign : x.msb <;> by_cases min : x = 0x80000000#32 <;>
    simp [absEval, sign, min, minSign, BitVec.zero_sub]

private theorem cmpMin (x : BitVec 32) : (x - 0x80000000#32 == 0#32) = (x == 0x80000000#32) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, BitVec.sub_eq_iff_eq_add, BitVec.zero_add]

private theorem gccHexBit (x : BitVec 32) :
    x.sshiftRight 6 &&& 1#32 = if x.getLsbD 6 then 1#32 else 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases low : i = 0
  · subst i
    rw [BitVec.getLsbD_and, BitVec.getLsbD_sshiftRight]
    change (x.getLsbD 6 && true) = _
    cases x.getLsbD 6 <;> rfl
  · have notOne : (1#32).getLsbD i = false := by
      simp [BitVec.getLsbD_ofNat, Nat.testBit_one_eq_true_iff_self_eq_zero, hi, low]
    simp only [BitVec.getLsbD_and, notOne, Bool.and_false]
    split
    · exact notOne.symm
    · simp

private theorem clangHexMask (x : BitVec 32) :
    (x <<< 25).sshiftRight 31 = if x.getLsbD 6 then BitVec.allOnes 32 else 0#32 := by
  have sign : (x <<< 25).msb = x.getLsbD 6 := by
    simp [BitVec.msb_eq_getLsbD_last]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  by_cases low : i = 0
  · subst i
    change (x <<< 25).getLsbD 31 = _
    rw [BitVec.getLsbD_shiftLeft]
    change x.getLsbD 6 = _
    cases x.getLsbD 6 <;> rfl
  · have upper : ¬ 31 + i < 32 := by omega
    simp only [Nat.not_le.mpr hi, decide_false, Bool.not_false, ite_eq_right upper,
      Bool.true_and, sign]
    cases x.getLsbD 6
    · simp only [Bool.false_eq_true, ite_false, BitVec.getLsbD_zero]
    · simp only [ite_true, BitVec.getLsbD_allOnes, decide_eq_true hi]

private theorem hexGccEval (x : BitVec 32) :
    let bit := (x.sshiftRight 6 &&& 1#32).setWidth 64
    (((bit + (bit <<< 3)).setWidth 32 + x) &&& 15#32).setWidth 8 = hexEval x := by
  dsimp only
  rw [gccHexBit, hexEval]
  cases h : x.getLsbD 6
  · simp only [h, Bool.false_eq_true, ite_false]
    change ((0#32 + x) &&& 15#32).setWidth 8 = ((x + 0#32) &&& 15#32).setWidth 8
    rw [BitVec.zero_add, BitVec.add_zero]
  · simp only [h, ite_true]
    change ((9#32 + x) &&& 15#32).setWidth 8 = ((x + 9#32) &&& 15#32).setWidth 8
    rw [BitVec.add_comm 9#32]

private theorem hexClangEval (x : BitVec 32) :
    ((((x <<< 25).sshiftRight 31 &&& 9#32) + x).setWidth 8 &&& 15#8) = hexEval x := by
  rw [clangHexMask, hexEval, BitVec.setWidth_and]
  cases h : x.getLsbD 6
  · simp only [h, Bool.false_eq_true, ite_false]
    change (0#32 + x).setWidth 8 &&& 15#8 = (x + 0#32).setWidth 8 &&& 15#8
    rw [BitVec.zero_add, BitVec.add_zero]
  · simp only [h, ite_true]
    change (9#32 + x).setWidth 8 &&& 15#8 = (x + 9#32).setWidth 8 &&& 15#8
    rw [BitVec.add_comm 9#32]

private theorem pageWindow (a : BitVec 64) :
    ((a >>> 12).setWidth 32) = ((a.setWidth 44 >>> 12).setWidth 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.reducePow]
  omega

private theorem gccPageEval (z : BitVec 64) :
    (((z - 4063#64) >>> 12).setWidth 32) =
      (((z.setWidth 44 - 4063#44) >>> 12).setWidth 32) := by
  have low : (z - 4063#64).setWidth 44 = z.setWidth 44 - 4063#44 := by
    rw [← BitVec.add_neg_eq_sub, BitVec.setWidth_add _ _ (by decide : 44 ≤ 64),
      ← BitVec.add_neg_eq_sub]
    rfl
  exact (pageWindow (z - 4063#64)).trans (congrArg (fun a : BitVec 44 => (a >>> 12).setWidth 32) low)

private theorem clangPageEval (z : BitVec 64) :
    (((0xffffffff021#64 + z) >>> 12).setWidth 32) =
      (((z.setWidth 44 - 4063#44) >>> 12).setWidth 32) := by
  have low : (0xffffffff021#64 + z).setWidth 44 = z.setWidth 44 - 4063#44 := by
    rw [BitVec.setWidth_add _ _ (by decide : 44 ≤ 64), ← BitVec.add_neg_eq_sub]
    change 0xffffffff021#44 + z.setWidth 44 = z.setWidth 44 + 0xffffffff021#44
    exact BitVec.add_comm _ _
  exact (pageWindow (0xffffffff021#64 + z)).trans
    (congrArg (fun a : BitVec 44 => (a >>> 12).setWidth 32) low)

local macro "instruction_pc" pc:ident : tactic =>
  `(tactic| (simp only [($pc:term), BitVec.add_zero, BitVec.add_assoc] <;> rfl))

local macro "advance" image:ident pc:ident off:num len:num insn:term : tactic =>
  `(tactic| refine next $image (off := $off) (len := $len) (i := $insn) (by instruction_pc $pc)
    (by decide) (by decide) (by rfl) (by exact id) (by rfl) (by rfl) ?_)

local macro "advance_with" image:ident pc:ident off:num len:num insn:term "by" body:tacticSeq : tactic =>
  `(tactic| refine next $image (off := $off) (len := $len) (i := $insn) (by instruction_pc $pc)
    (by decide) (by decide) (by rfl) (by exact id) (by rfl) (by $body) ?_)

-- The last listed step determines the witness of the exact pre-RET core.
open Lean Elab Tactic Meta in
local elab "return_at" initial:ident image:ident pc:ident call:ident off:num : tactic =>
  withMainContext do
    let target ← instantiateMVars (← getMainTarget)
    unless target.isAppOfArity ``FirstReturn 5 do
      throwError "expected a first-return goal"
    let current := target.getArg! 3
    let final := target.getArg! 4
    unless final.isAppOfArity ``finishRegisters 3 do
      throwError "expected the caller frame"
    let witness := final.getArg! 2
    unless witness.isMVar do throwError "expected an unassigned return-state witness"
    let core ← whnf (Expr.proj ``MState 0 current)
    witness.mvarId!.assign core
    evalTactic (← `(tactic| refine ret (initial := $initial) (off := $off) $image
      (by instruction_pc $pc) (by decide) (by rfl) $call
      (by simp [State.read, State.write, Silmaril.Machine.RegisterFile.write,
        Ext.Sz.write, Ext8.BReg.write, Ext.writeByte])))

private abbrev baseI (i : Ext.Instr) : Ext9.Instr := .ext8 (.base i)

local macro "prove_frame" : tactic =>
  `(tactic| (refine ⟨rfl, ?_⟩ <;> (intro reg hax hcx hdx) <;>
    simp [State.read, State.write, Silmaril.Machine.RegisterFile.write,
      Ext.Sz.write, Ext8.BReg.write, Ext.writeByte, hax, hcx, hdx]))

theorem absGcc_validates : Correct absGccObject (fun _ => True) absEval 9 := by
  intro bias m exit mapped call _
  have pc := mapped.rip
  have image := loaded mapped
  by_cases sign : ((m.core.regs .rdi).setWidth 32).msb = true
  · refine ⟨8, ?result, by decide, ?frame, ?value, ?trace⟩
    case trace =>
      advance image pc 0 2 (baseI (.mov .d (.reg .rax) .rdi))
      advance image pc 2 2 (baseI (.test .d (.reg .rdi) .rdi))
      advance_with image pc 4 2 (baseI (.jcc8 .ns 18#8)) by
        simp [Ext9.exec, Ext.exec, Ext.Sz.read, Ext.Sz.write, Ext.Sz.bits, State.read, State.write,
          Silmaril.Machine.RegisterFile.write]
        erw [testSign ((m.core.regs .rdi).setWidth 32)]
        simp [sign]
        rfl
      advance image pc 6 2 (baseI (.mov .d (.reg .rdx) .rdi))
      advance image pc 8 5 (baseI (.movI32 .rax 0x7fffffff#32))
      advance image pc 13 2 (baseI (.unary .d .neg (.reg .rdx)))
      advance image pc 15 6 (baseI (.aluI .d .cmp (.reg .rdi) 0x80000000#32))
      advance image pc 21 3 (baseI (.cmov .d .ne .rax (.reg .rdx)))
      return_at m image pc call 24
    case frame => prove_frame
    case value =>
      simp [State.read, State.write, Silmaril.Machine.RegisterFile.write, Ext.Sz.write,
        Ext.Sz.read, absEval, Ext.isZeroN, sign]
      erw [cmpMin ((m.core.regs .rdi).setWidth 32)]
      by_cases min : (m.core.regs .rdi).setWidth 32 = 0x80000000#32
      · simp [min]
      · simp [min]
        rfl
  · refine ⟨3, ?nonnegResult, by decide, ?nonnegFrame, ?nonnegValue, ?nonnegTrace⟩
    case nonnegTrace =>
      advance image pc 0 2 (baseI (.mov .d (.reg .rax) .rdi))
      advance image pc 2 2 (baseI (.test .d (.reg .rdi) .rdi))
      advance_with image pc 4 2 (baseI (.jcc8 .ns 18#8)) by
        simp [Ext9.exec, Ext.exec, Ext.Sz.read, Ext.Sz.write, Ext.Sz.bits, State.read, State.write,
          Silmaril.Machine.RegisterFile.write]
        erw [testSign ((m.core.regs .rdi).setWidth 32)]
        simp [sign]
        rfl
      return_at m image pc call 24
    case nonnegFrame => prove_frame
    case nonnegValue =>
      simp [State.read, State.write, Silmaril.Machine.RegisterFile.write, Ext.Sz.write,
        Ext.Sz.read, absEval, sign]

theorem absClang_validates : Correct absClangObject (fun _ => True) absEval 7 := by
  intro bias m exit mapped call _
  have pc := mapped.rip
  have image := loaded mapped
  refine ⟨6, ?result, by decide, ?frame, ?value, ?trace⟩
  case trace =>
    advance image pc 0 2 (baseI (.mov .d (.reg .rcx) .rdi))
    advance image pc 2 2 (baseI (.unary .d .neg (.reg .rcx)))
    advance image pc 4 5 (baseI (.movI32 .rax 0x7fffffff#32))
    advance image pc 9 3 (baseI (.cmov .d .no .rax (.reg .rcx)))
    advance image pc 12 2 (baseI (.test .d (.reg .rdi) .rdi))
    advance image pc 14 3 (baseI (.cmov .d .ns .rax (.reg .rdi)))
    return_at m image pc call 17
  case frame => prove_frame
  case value =>
    simp [State.read, State.write, Silmaril.Machine.RegisterFile.write, Ext.Sz.write,
      Ext.Sz.read]
    exact absClangEval _

theorem hexGcc_validates : Correct hexGccObject (fun _ => True) hexEval 7 := by
  intro bias m exit mapped call _
  have pc := mapped.rip
  have image := loaded mapped
  refine ⟨6, ?result, by decide, ?frame, ?value, ?trace⟩
  case trace =>
    advance image pc 0 2 (baseI (.mov .d (.reg .rax) .rdi))
    advance image pc 2 3 (baseI (.shift .d .sar (.reg .rax) (.imm 6#8)))
    advance image pc 5 3 (baseI (.aluI8 .d .and (.reg .rax) 1#8))
    advance image pc 8 3 (baseI (.lea .d .rax ⟨.reg .rax, some ⟨.rax, 3#2, by decide⟩, 0#32, by decide⟩))
    advance image pc 11 2 (baseI (.alu .d .add (.reg .rax) .rdi))
    advance image pc 13 3 (baseI (.aluI8 .d .and (.reg .rax) 15#8))
    return_at m image pc call 16
  case frame => prove_frame
  case value =>
    simp [State.read, State.write, Silmaril.Machine.RegisterFile.write, Ext.Sz.write,
      Ext.Sz.read, Ext8.BReg.write, Ext8.BReg.read, Ext.writeByte, Ext.Mem.addr, Ext.Index.value,
      Ext.Count.raw, Ext.ShiftOp.result, Ext.AluOp.resultN]
    exact hexGccEval _

theorem hexClang_validates : Correct hexClangObject (fun _ => True) hexEval 7 := by
  intro bias m exit mapped call _
  have pc := mapped.rip
  have image := loaded mapped
  refine ⟨6, ?result, by decide, ?frame, ?value, ?trace⟩
  case trace =>
    advance image pc 0 2 (baseI (.mov .d (.reg .rax) .rdi))
    advance image pc 2 3 (baseI (.shift .d .shl (.reg .rax) (.imm 25#8)))
    advance image pc 5 3 (baseI (.shift .d .sar (.reg .rax) (.imm 31#8)))
    advance image pc 8 3 (baseI (.aluI8 .d .and (.reg .rax) 9#8))
    advance image pc 11 2 (baseI (.alu .d .add (.reg .rax) .rdi))
    advance image pc 13 2 (.ext8 (.new (.aluA .and 15#8)))
    return_at m image pc call 15
  case frame => prove_frame
  case value =>
    simp [State.read, State.write, Silmaril.Machine.RegisterFile.write, Ext.Sz.write,
      Ext.Sz.read, Ext8.BReg.write, Ext8.BReg.read, Ext.writeByte, Ext.Mem.addr, Ext.Index.value,
      Ext.Count.raw, Ext.ShiftOp.result, Ext.AluOp.resultN]
    exact hexClangEval _

theorem walGcc_validates : Correct walGccObject (fun _ => True) walEval 4 := by
  intro bias m exit mapped call _
  have pc := mapped.rip
  have image := loaded mapped
  refine ⟨3, ?result, by decide, ?frame, ?value, ?trace⟩
  case trace =>
    advance image pc 0 6 (baseI (.lea .d .rax ⟨.reg .rdi, none, 4096#32, by decide⟩))
    advance image pc 6 6 (baseI (.aluA .q .sub 4063#32))
    advance image pc 12 4 (baseI (.shift .q .shr (.reg .rax) (.imm 12#8)))
    return_at m image pc call 16
  case frame => prove_frame
  case value =>
    simp [State.read, State.write, Silmaril.Machine.RegisterFile.write, Ext.Sz.write,
      Ext.Sz.read, Ext8.BReg.write, Ext8.BReg.read, Ext.writeByte, Ext.Mem.addr, Ext.Index.value,
      Ext.Count.raw, Ext.ShiftOp.result, Ext.AluOp.resultN, BitVec.setWidth_add]
    let x : BitVec 32 := (m.core.regs .rdi).setWidth 32
    change ((((x + 4096#32).setWidth 64 - 4063#64) >>> 12).setWidth 32) = walEval x
    simpa only [walEval, BitVec.setWidth_setWidth_of_le _ (by decide : 44 ≤ 64)] using
      gccPageEval ((x + 4096#32).setWidth 64)

theorem walClang_validates : Correct walClangObject (fun _ => True) walEval 5 := by
  intro bias m exit mapped call _
  have pc := mapped.rip
  have image := loaded mapped
  refine ⟨4, ?result, by decide, ?frame, ?value, ?trace⟩
  case trace =>
    advance image pc 0 6 (baseI (.lea .d .rcx ⟨.reg .rdi, none, 4096#32, by decide⟩))
    advance image pc 6 10 (baseI (.movabs .rax 0xffffffff021#64))
    advance image pc 16 3 (baseI (.alu .q .add (.reg .rax) .rcx))
    advance image pc 19 4 (baseI (.shift .q .shr (.reg .rax) (.imm 12#8)))
    return_at m image pc call 23
  case frame => prove_frame
  case value =>
    simp [State.read, State.write, Silmaril.Machine.RegisterFile.write, Ext.Sz.write,
      Ext.Sz.read, Ext8.BReg.write, Ext8.BReg.read, Ext.writeByte, Ext.Mem.addr, Ext.Index.value,
      Ext.Count.raw, Ext.ShiftOp.result, Ext.AluOp.resultN, BitVec.setWidth_add]
    let x : BitVec 32 := (m.core.regs .rdi).setWidth 32
    change (((0xffffffff021#64 + (x + 4096#32).setWidth 64) >>> 12).setWidth 32) = walEval x
    simpa only [walEval, BitVec.setWidth_setWidth_of_le _ (by decide : 44 ≤ 64)] using
      clangPageEval ((x + 4096#32).setWidth 64)

end Silmaril.Proofs.Elf.Corpus.SqliteDiagnosticB
