module

public import Silmaril.Elf.Corpus.SqliteJulianDay.Defs
import Silmaril.X86.PureLeaf.Thms
import Silmaril.X86.Ext.Lemmas
import Init.Omega

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteJulianDay

open Silmaril.Elf.Corpus.SqliteJulianDay
open Silmaril.Formats Silmaril.Formats.Sqlite
open Silmaril.X86 (MState State Word)
open Silmaril.X86.Ext
open Silmaril.X86.PureLeaf

private theorem unsigned_iff (arg : Word) :
    arg.toNat ≤ 464269060799999 ↔ 0 ≤ arg.toInt ∧ arg.toInt ≤ DateTime.maxIJD := by
  have h := arg.isLt
  rw [BitVec.toInt_eq_toNat_cond]
  unfold DateTime.maxIJD
  split <;> omega

private theorem compare_bound (arg : Word) :
    Cond.ae.eval (subFlagsN (0x1a6401072fdff : Word) arg) = some (DateTime.validIJD arg.toInt) := by
  rw [eval_after_cmp_q]
  simp only [Cond.afterCmp, BitVec.ult_eq_decide, ← decide_not, Option.some.injEq,
    DateTime.validIJD, decide_eq_decide, Nat.not_lt]
  exact unsigned_iff arg

theorem candidate_result (s : State) :
    (evalRegisterOps candidate s).read .rax = result (s.read .rdi) := by
  simp (disch := decide) only [candidate, evalRegisterOps, List.foldl_cons, List.foldl_nil,
    RegisterOp.eval, State.read_write_same, State.read_write_other, compare_bound,
    Option.getD_some, Sz.write, writeByte_read_low, result]
  split <;> rfl

theorem candidate_checks : checkRegisters object candidate = true := by decide +kernel

theorem first_return {raw : ELF.Bytes} {sectionBase : Nat} {m : MState} {exit : Word}
    (_bound : Bound raw object) (mapped : EntryMapped object sectionBase m)
    (call : CallReady m exit) :
    ∃ final, FirstReturn exit (m.core.read .rsp).toNat 4 m final ∧
      final.core.read .rax = result (m.core.read .rdi) ∧ final.memory = m.memory := by
  refine ⟨_, check_registers_sound candidate_checks mapped call, ?_, rfl⟩
  simpa [finishRegisters] using candidate_result m.core

end Silmaril.Proofs.Elf.Corpus.SqliteJulianDay
