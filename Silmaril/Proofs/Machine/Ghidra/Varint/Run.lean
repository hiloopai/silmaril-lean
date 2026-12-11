module

public import Silmaril.Machine.Ghidra.Varint.Defs
import Silmaril.Proofs.Machine.Ghidra.Varint.Count

namespace Silmaril.Machine.Ghidra.Varint.Proofs

set_option maxRecDepth 4096

-- Project the registers of a straight-line packet. The step equations below
-- establish successful execution, including every temporary and flag write.
private def after (ops : List Op) (r : Regs) : Regs :=
  match executeOps 0 ops ⟨r, []⟩ with
  | .ok (.next _ next) => next
  | _ => r

private theorem shift_rdi (r : Regs) : (after ops0 r).rdi = r.rdi / 128 := by rfl

private theorem shift_rax (r : Regs) : (after ops0 r).rax = r.rax := by rfl

private theorem shift_zf (r : Regs) :
    (after ops0 r).zf = if r.rdi / 128 = 0 then 1 else 0 := by
  change (0 &&& r.zf ||| (1 &&& (if r.rdi / 128 = 0 then 1 else 0))) = _
  split <;> simp

private theorem inc_rdi (r : Regs) : (after ops16 r).rdi = r.rdi := by cases r; rfl

private theorem inc_rax (r : Regs) (h : r.rax < 10) :
    (after ops16 r).rax = r.rax + 1 := by
  change (r.rax / 4294967296 * 4294967296 + (r.rax % 4294967296 + 1) % 4294967296) %
    4294967296 = _
  omega

private theorem entry (r : Regs) (n : Nat) :
    let q := { after ops0 r with rax := 1 }
    execute code (n + 3) 0 r = execute code n (if q.zf = 0 then 11 else 32) q := by
  rfl

private theorem body (r : Regs) (n : Nat) :
    let q := after ops0 (after ops16 r)
    execute code (n + 3) 16 r =
      execute code n (if q.zf ^^^ 1 = 0 then 25 else 16) q := by
  rfl

/-- Each visit to offset 16 counts one more digit of the nonzero remainder. -/
private theorem loop (spare k : Nat) (r : Regs) (nonzero : r.rdi ≠ 0)
    (fits : r.rdi < 128 ^ k) (room : r.rax + k ≤ 10) :
    ∃ final, execute code (spare + 3 * k + 1) 16 r = .ok final ∧
      final.rdi = 0 ∧ final.rax = r.rax + groups k r.rdi := by
  induction k generalizing r with
  | zero => simp only [Nat.pow_zero] at fits; omega
  | succ k ih =>
    let q := after ops0 (after ops16 r)
    have remainder : q.rdi = r.rdi / 128 := by simp only [q, shift_rdi, inc_rdi]
    have count : q.rax = r.rax + 1 := by
      rw [show q.rax = (after ops16 r).rax from shift_rax _]
      exact inc_rax r (by omega)
    have flag : q.zf = if r.rdi / 128 = 0 then 1 else 0 := by simp only [q, shift_zf, inc_rdi]
    have step := body r (spare + 3 * k + 1)
    change execute code (spare + 3 * (k + 1) + 1) 16 r =
      execute code (spare + 3 * k + 1)
        (if q.zf ^^^ 1 = 0 then 25 else 16) q at step
    rw [step, flag, groups]
    by_cases small : r.rdi < 128
    · have z : r.rdi / 128 = 0 := by omega
      simp only [z, small, ↓reduceIte]
      exact ⟨q, rfl, remainder.trans z, count⟩
    · have nz : r.rdi / 128 ≠ 0 := by omega
      simp only [nz, small, ↓reduceIte]
      rw [Nat.pow_succ] at fits
      have bound : q.rdi < 128 ^ k := by rw [remainder]; omega
      obtain ⟨final, ran, done, total⟩ := ih q (by omega) bound (by omega)
      exact ⟨final, ran, done, by rw [total, count, remainder, Nat.add_assoc]⟩

public theorem finished (spare : Nat) (r : Regs) (bound : r.rdi < 2^64) :
    ∃ final, execute code (spare + budget) 0 r = .ok final ∧
      final.rdi = 0 ∧ final.rax = groups 10 r.rdi := by
  let q := { after ops0 r with rax := 1 }
  have remainder : q.rdi = r.rdi / 128 := shift_rdi r
  have flag : q.zf = if r.rdi / 128 = 0 then 1 else 0 := shift_zf r
  have step := entry r (spare + 29)
  change execute code (spare + budget) 0 r =
    execute code (spare + 29) (if q.zf = 0 then 11 else 32) q at step
  rw [step, flag, groups]
  by_cases small : r.rdi < 128
  · have z : r.rdi / 128 = 0 := by omega
    simp only [z, small, ↓reduceIte]
    exact ⟨q, rfl, remainder.trans z, rfl⟩
  · have nz : r.rdi / 128 ≠ 0 := by omega
    simp only [nz, small, ↓reduceIte]
    have skip (n : Nat) (s : Regs) : execute code (n + 1) 11 s = execute code n 16 s := rfl
    have fits : q.rdi < 128 ^ 9 := by rw [remainder]; omega
    obtain ⟨final, ran, done, total⟩ := loop spare 9 q (by omega) fits (by change 1 + 9 ≤ 10; decide)
    exact ⟨final, (skip (spare + 28) q).trans ran, done, by rw [total, remainder]⟩

public theorem length_eq {σ : Type} (x : UInt64) (caller : σ) :
    runLength x caller = .ok (measured x, caller) := by
  obtain ⟨r, ran, _, value⟩ := finished 0 { rdi := x.toNat } x.toNat_lt
  have fits : groups 10 x.toNat < modulus 4 := Nat.lt_of_le_of_lt (groups_le _ _) (by decide)
  simp only [Nat.zero_add] at ran
  simp only [runLength, ran, bind, Except.bind, value, Nat.mod_eq_of_lt fits, measured]
  rfl

end Silmaril.Machine.Ghidra.Varint.Proofs
