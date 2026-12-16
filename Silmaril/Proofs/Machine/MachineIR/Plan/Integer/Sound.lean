module

public import Silmaril.Machine.MachineIR.Plan.Integer.Defs

/-! Equality with the typed executors. The memory splits are on the actual
permission-checked accesses, before inspecting any result-dependent guard. -/

namespace Silmaril.Proofs.Machine.MachineIR.Plan.Integer
open Silmaril.Machine.MachineIR.Plan.Integer
open Silmaril.Machine.MachineIR (State Stop Result Source Op)
open Silmaril.X86 hiding State
open Silmaril.X86.Features hiding State Result

private abbrev atNext (b : Builder) (s : State) (pc : Word) : Result :=
  Summary.eval (fun c => b c pc) s

private theorem ext8_eq {i : Ext8.New} {b : Builder} (h : ext8 i = some b)
    (s : State) (pc : Word) :
    s.integer (Ext8.execNew i s.cpu.core s.memory pc) = atNext b s pc := by
  unfold ext8 at h
  split at h <;> cases h
  · rename_i op dst imm
    cases op <;> rfl
  · rename_i dst src
    cases dst with
    | reg => rfl
    | mem a =>
      simp only [Ext8.execNew, Ext8.RM8.write, atNext, Summary.eval, move8, Effect.run]
      cases Ext.storeN s.memory (a.addr s.cpu.core pc) 1 ((src.read s.cpu.core).setWidth 64) <;> rfl
  · rename_i sx sz dst src
    cases src with
    | reg => rfl
    | mem a =>
      simp only [Ext8.execNew, Ext8.RM8.read, atNext, Summary.eval, extend8, read8, Effect.run]
      cases Ext.loadN s.memory (a.addr s.cpu.core pc) 1 <;> rfl

private theorem ext9_eq {i : Ext9.New} {b : Builder} (h : ext9 i = some b)
    (s : State) (pc : Word) :
    s.integer (Ext9.execNew i s.cpu.core s.memory pc) = atNext b s pc := by
  unfold ext9 at h
  split at h <;> cases h
  · rename_i src imm
    cases src with
    | reg => rfl
    | mem a =>
      simp only [Ext9.execNew, Ext8.RM8.read, atNext, Summary.eval, test8, read8, Effect.run]
      cases Ext.loadN s.memory (a.addr s.cpu.core pc) 1 <;> rfl
  · rename_i op dst src
    cases src with
    | reg => cases op <;> rfl
    | mem a =>
      simp only [Ext9.execNew, Ext.readNarrow, Ext.Narrow.bytes, atNext, Summary.eval, alu16,
        read16, Effect.run]
      cases Ext.loadN s.memory (a.addr s.cpu.core pc) 2 with
      | none => rfl
      | some => cases op <;> rfl
  · rename_i sz sub dst src
    cases src <;>
      simp only [Ext9.execNew, Ext9.carryStep, Ext.readRM, atNext, Summary.eval, carryR, carry,
        Effect.run]
    · cases s.cpu.core.flags.carry <;> rfl
    · rename_i a
      cases Ext.loadN s.memory (a.addr s.cpu.core pc) sz.bytes <;>
        cases s.cpu.core.flags.carry <;> rfl
  · rfl

private theorem small_eq (i : Silmaril.Machine.MachineIR.Small) (s : State) (pc : Word) :
    s.integer (i.exec s.cpu.core s.memory pc) = atNext (small i) s pc := by
  cases i with
  | negAcc => rfl
  | cmovne16 dst a =>
    simp only [Silmaril.Machine.MachineIR.Small.exec, Ext.readNarrow, Ext.Narrow.bytes,
      Ext.Cond.eval, atNext, Summary.eval, small, read16, Effect.run]
    cases Ext.loadN s.memory (a.addr s.cpu.core pc) 2 with
    | none => rfl
    | some x =>
      cases s.cpu.core.flags.zero with
      | none => rfl
      | some b => cases b <;> rfl
  | movsx16 dst a =>
    simp only [Silmaril.Machine.MachineIR.Small.exec, Ext.readNarrow, Ext.Narrow.bytes,
      atNext, Summary.eval, small, read8, Effect.run]
    cases Ext.loadN s.memory (a.addr s.cpu.core pc) 1 <;> rfl

private theorem locked_eq (sz : Ext.Sz) (a : Ext.Mem) (imm : BitVec 32) (s : State) (pc : Word) :
    s.integer (Atomic9.execNew (.lockAluI sz .or a imm) s.cpu.core s.memory pc) =
      atNext (lockOr sz a imm) s pc := by
  simp only [Atomic9.execNew, Ext.aluStep, Ext.readRM, Ext.writeRM, Ext.AluOp.resultN,
    atNext, Summary.eval, lockOr, Effect.run]
  cases Ext.loadN s.memory (a.addr s.cpu.core pc) sz.bytes with
  | none => rfl
  | some x =>
    simp only [Option.map_some, reduceCtorEq, ↓reduceIte]
    cases Ext.storeN s.memory (a.addr s.cpu.core pc) sz.bytes
      ((x.setWidth sz.bits ||| imm.signExtend sz.bits).setWidth 64) <;> rfl

private theorem shift_eq (op : Ext.ShiftOp) (dst : Reg) (count : Ext.Count) (s : State) (pc : Word) :
    s.integer (Narrow9.shift16Step op (.reg dst) count s.cpu.core s.memory pc) =
      atNext (shift16 op dst count) s pc := by
  simp only [Narrow9.shift16Step, Ext.readNarrow, atNext, Summary.eval, shift16, shift]
  split <;> rfl

private theorem rotate_eq (op : Ext.ShiftOp) (dst : Ext8.BReg) (count : Ext.Count)
    (s : State) (pc : Word) :
    s.integer (Narrow9.rot8Step op (.reg dst) count s.cpu.core s.memory pc) =
      atNext (rotate8 op dst count) s pc := by
  simp only [Narrow9.rot8Step, Ext8.RM8.read, atNext, Summary.eval, rotate8, shift]
  split <;> rfl

private theorem carry8_eq (sub : Bool) (y : Byte) (s : State) (pc : Word) :
    s.integer (Narrow9.carry8Step sub (.reg (.low .rax)) y s.cpu.core s.memory pc) =
      atNext (carry8 sub y) s pc := by
  simp only [Narrow9.carry8Step, Ext8.RM8.read, atNext, Summary.eval, carry8, carry]
  cases s.cpu.core.flags.carry <;> rfl

private theorem string_eq (i : Str9D.Str) (n : Nat) (s : State) :
    (Source.stringOp i).exec n s = ((string i).withLength n).eval s := by
  simp only [Source.exec, Str9D.execStr, Builder.withLength, Summary.eval, string, advance]
  by_cases hz : i.rep ∧ s.cpu.core.read .rcx = 0
  · simp only [hz, ↓reduceIte]; rfl
  simp only [hz, ↓reduceIte]
  cases i.src <;> simp only [Bool.false_eq_true, ↓reduceIte, Effect.run]
  · cases Ext.storeN s.memory (s.cpu.core.read .rdi) i.width
      (((s.cpu.core.read .rax).setWidth (8 * i.width)).setWidth 64) <;> rfl
  · cases Ext.loadN s.memory (s.cpu.core.read .rsi) i.width with
    | none => rfl
    | some x => simp only; cases Ext.storeN s.memory (s.cpu.core.read .rdi) i.width x <;> rfl

private theorem movsq_eq (s : State) (pc : Word) :
    s.integer (Str9.execStr .repMovsq s.cpu.core s.memory pc) =
      atNext (string .repMovsq) s pc := by
  simp only [Str9.execStr, Str9.repElem, atNext, Summary.eval, string, advance, Str9D.Str.rep,
    Str9D.Str.src, Str9D.Str.width, true_and, ↓reduceIte, ite_not]
  by_cases hz : s.cpu.core.read .rcx = 0
  · simp only [hz, ↓reduceIte]; rfl
  simp only [hz, ↓reduceIte, Effect.run]
  cases Ext.loadN s.memory (s.cpu.core.read .rsi) 8 with
  | none => rfl
  | some x => simp only; cases Ext.storeN s.memory (s.cpu.core.read .rdi) 8 x <;> rfl

private theorem stosq_eq (s : State) (pc : Word) :
    s.integer (Str9.execStr .repStosq s.cpu.core s.memory pc) =
      atNext (string .repStosq) s pc := by
  simp only [Str9.execStr, Str9.repElem, atNext, Summary.eval, string, advance, Str9D.Str.rep,
    Str9D.Str.src, Str9D.Str.width, true_and, Bool.false_eq_true, ↓reduceIte, ite_not,
    Nat.reduceMul, BitVec.setWidth_eq]
  by_cases hz : s.cpu.core.read .rcx = 0
  · simp only [hz, ↓reduceIte]; rfl
  simp only [hz, ↓reduceIte, Effect.run]
  cases Ext.storeN s.memory (s.cpu.core.read .rdi) 8 (s.cpu.core.read .rax) <;> rfl

private theorem stosd_eq (s : State) (pc : Word) :
    s.integer (Str9FsX.execStosd s.cpu.core s.memory pc) =
      atNext (string .repStosd) s pc := by
  simp only [Str9FsX.execStosd, atNext, Summary.eval, string, advance, Str9D.Str.rep, Str9D.Str.src,
    Str9D.Str.width, true_and, Bool.false_eq_true, ↓reduceIte, ite_not, Nat.reduceMul]
  by_cases hz : s.cpu.core.read .rcx = 0
  · simp only [hz, ↓reduceIte]; rfl
  simp only [hz, ↓reduceIte, Effect.run]
  cases Ext.storeN s.memory (s.cpu.core.read .rdi) 4
    (((s.cpu.core.read .rax).setWidth 32).setWidth 64) <;> rfl

private theorem integer_eq {i : Str9FsXN.Instr} {b : Builder} (h : integer i = some b)
    (n : Nat) (s : State) : (Source.int i).exec n s = (b.withLength n).eval s := by
  unfold integer at h
  split at h
  · exact ext8_eq h s _
  · exact ext9_eq h s _
  · cases h; exact movsq_eq s _
  · cases h; exact stosq_eq s _
  · cases h; exact stosd_eq s _
  · cases h; exact locked_eq _ _ _ s _
  · cases h; exact shift_eq _ _ _ s _
  · cases h; exact rotate_eq _ _ _ s _
  · cases h; exact carry8_eq _ _ s _
  · cases h

private theorem base_eq {i : BaseInt.Instr} {b : Builder} (h : baseInt i = some b)
    (n : Nat) (s : State) : (Source.baseInt i).exec n s = (b.withLength n).eval s := by
  unfold baseInt at h
  split at h <;> cases h
  · rename_i sz op dst src
    cases src <;> cases op <;> rfl
  · rename_i sz op a k
    simp only [Source.exec, BaseInt.execCore, BaseInt.bitStep, BaseInt.Width.loadAt,
      BaseInt.Width.storeAt, Builder.withLength, Summary.eval, bitMem, Effect.run]
    let addr := a.addr s.cpu.core (s.cpu.core.rip + BitVec.ofNat 64 n)
    cases Ext.loadN s.memory addr sz.bytes with
    | none => rfl
    | some x =>
      simp only [Option.map_some]
      cases op.modify (x.setWidth sz.bits) (k.toNat % sz.bits) with
      | none => rfl
      | some v =>
        simp only [Effect.run]
        cases Ext.storeN s.memory addr sz.bytes (v.setWidth 64) <;> rfl
  · rename_i sz left dst src k
    simp only [Source.exec, BaseInt.execCore, BaseInt.shdStep, BaseInt.isMemOp, Bool.false_eq_true,
      and_false, ↓reduceIte, Builder.withLength, Summary.eval, doubleShift]
    cases sz <;> simp only [BaseInt.Width.readRM, Ext.readRM, Ext.readNarrow,
      reduceCtorEq, ↓reduceIte] <;>
      split_ifs <;> rfl

public theorem summarize_sound {op : Op} {p : Summary} (h : summarize op = some p) (s : State) :
    op.eval s = p.eval s := by
  unfold summarize at h
  split at h
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    exact integer_eq hb _ s
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    exact base_eq hb _ s
  · cases h; exact small_eq _ s _
  · cases h; exact string_eq _ _ s
  · cases h

end Silmaril.Proofs.Machine.MachineIR.Plan.Integer
