module

public import Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.Instruction.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.Proofs

open Silmaril.X86.Concurrency
open Silmaril.Isotope.LambdaSSA.Semantics
open Silmaril.Sail.BitVec (Atom w64 readWord)
open Futex (Addr Word)
open Instruction

private theorem widen_mod (v : Word) :
    (BitVec.ofNat 64 v.toNat).toNat % 2 ^ (8 * 4) = v.toNat := by
  have h := v.isLt
  simp only [BitVec.toNat_ofNat]
  omega

theorem cir_result (c : Cmd) (old : Word) (rs : Cir.Regs) :
    c.op.cir.result rs 4 old.toNat (BitVec.ofNat 64 c.desired.toNat) = (c.next old).toNat := by
  obtain ⟨a, op, v⟩ := c
  cases op with
  | exchangeAcquire | exchangeRelease => exact widen_mod v
  | cas expected =>
    simp only [Op.cir, Cir.RmwOp.result, Cir.Expr.eval, widen_mod, Cmd.next, Cmd.succeeds]
    by_cases h : old = expected
    · simp [h]
    · have ne : old.toNat ≠ expected.toNat := fun hh => h (BitVec.eq_of_toNat_eq hh)
      simp [h, ne]

private theorem ptr_inj {a b : Addr} (h : ptr a = ptr b) : a = b := by
  have ha := a.fits
  have hb := b.fits
  have eq := congrArg (fun v => (readWord w64 v).map BitVec.toNat) h
  simp [ptr, readWord, w64] at eq
  have he : a.val = b.val := by omega
  cases a; cases b; cases he; rfl

theorem eval_iff {T S : Type} (H : Control.Handler api T (Event T) S) (t : T)
    (i : Opcode) (env : Env Atom) (a : Addr) (atZero : env 0 = ptr a) (s s' : S) (v : Val) :
    Tm.Eval (instr H t) env (term i) s v s' ↔
      ∃ old, v = word old ∧
        H t ⟨a, i.op, i.desired⟩ old ⟨t, ⟨a, i.op, i.desired⟩, old⟩ s s' := by
  constructor
  · intro h
    cases h with
    | op arg step =>
      cases arg
      obtain ⟨b, old, addr, result, ran⟩ := step
      have eq := ptr_inj (addr.symm.trans atZero)
      subst b
      exact ⟨old, result, ran⟩
  · rintro ⟨old, result, ran⟩
    exact .op .var ⟨a, old, atZero, result, ran⟩

end Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.Proofs
