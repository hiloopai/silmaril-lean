module

public import Silmaril.Machine.Ghidra.Oracle.Defs
public import Silmaril.Machine.Ghidra.Varint.Thms

namespace Silmaril.Machine.Ghidra.Oracle.Proofs

open Varint (groups)

private theorem next (m : Memory) (n : Nat) (r t : Registers) (f c : Nat)
    (hd : r.di < 2^64) (ha : r.ax < 2^64) (row : summary r = some ⟨f, c, .next t⟩) :
    execute m (n + 1) r = execute m n t := by
  rw [execute, step, ite_eq_right (by omega), row]

private theorem increment (d a : Nat) (z : Bool) (lo : 1 ≤ a) (hi : a ≤ 9) :
    summary ⟨16, 8, d, a, z⟩ = some ⟨3, 0, .next ⟨19, 8, d, a + 1, false⟩⟩ := by
  have cases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem outside (s : Registers) (h : ¬ Supported s) : summary s = none := by
  unfold summary
  split
  · rfl
  · rename_i sp
    simp [Supported] at h
    specialize h (by simpa using sp)
    split <;> first | rfl | omega | (split <;> first | rfl | omega)

public theorem checked : Certificate image summary where
  imageEq := rfl
  outside := outside
  shift0 _ _ _ := ⟨rfl, rfl⟩
  move4 _ _ _ := ⟨rfl, rfl⟩
  taken9 _ _ := ⟨rfl, rfl⟩
  fall9 _ _ := ⟨rfl, rfl⟩
  nop11 _ _ := ⟨rfl, rfl⟩
  add16 d a z lo hi := ⟨rfl, increment d a z lo hi⟩
  shift19 _ _ _ := ⟨rfl, rfl⟩
  taken23 _ _ := ⟨rfl, rfl⟩
  fall23 _ _ := ⟨rfl, rfl⟩
  ret25 _ _ _ := ⟨rfl, rfl⟩
  nop26 _ _ := ⟨rfl, rfl⟩
  ret32 _ _ _ := ⟨rfl, rfl⟩

/-- A successful certificate determines the entire projected function. -/
public theorem unique {b : List UInt8} {f : Registers → Option Row} (c : Certificate b f) :
    f = summary := by
  funext s
  by_cases inside : Supported s
  · obtain ⟨pc, sp, d, a, z⟩ := s
    simp only [Supported, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with ⟨rfl, pcs | ⟨nops, rfl⟩ | ⟨rfl, lo, hi⟩⟩
    · rcases pcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact (c.shift0 d a z).2
      · exact (c.move4 d a z).2
      · cases z with
        | false => exact (c.fall9 d a).2
        | true => exact (c.taken9 d a).2
      · exact (c.shift19 d a z).2
      · cases z with
        | false => exact (c.taken23 d a).2
        | true => exact (c.fall23 d a).2
      · exact (c.ret25 d a z).2
      · exact (c.ret32 d a z).2
    · rcases nops with rfl | rfl
      · exact (c.nop11 d z).2
      · exact (c.nop26 d z).2
    · exact (c.add16 d a z lo hi).2.trans (increment d a z lo hi).symm
  · exact (c.outside s inside).trans (checked.outside s inside).symm

private theorem pop (m : Memory) (n target pc ax : Nat) (hp : pc = 25 ∨ pc = 32)
    (h : Linked m target) (ha : ax < 2^64) :
    execute m (n + 1) ⟨pc, 8, 0, ax, true⟩ = .ok ⟨target, 16, 0, ax, true⟩ := by
  have row : summary ⟨pc, 8, 0, ax, true⟩ =
      some ⟨1, 0, .ret stack (fun t => ⟨t, 16, 0, ax, true⟩)⟩ := by
    rcases hp with rfl | rfl
    · exact (checked.ret25 _ _ _).2
    · exact (checked.ret32 _ _ _).2
  simp [execute, step, row, h.1, h.2, Nat.not_le.mpr ha]

private theorem branch (m : Memory) (n d a : Nat) (hd : d < 2^64) (ha : a < 2^64)
    (z : Bool) (loop : Bool) :
    execute m (n + 1) ⟨if loop then 23 else 9, 8, d, a, z⟩ =
    execute m n ⟨if loop then (if z then 25 else 16) else (if z then 32 else 11), 8, d, a, z⟩ := by
  cases loop <;> cases z
  · exact next m n _ _ 1 0 hd ha (checked.fall9 ..).2
  · exact next m n _ _ 2 0 hd ha (checked.taken9 ..).2
  · exact next m n _ _ 2 0 hd ha (checked.taken23 ..).2
  · exact next m n _ _ 1 0 hd ha (checked.fall23 ..).2

private theorem start (m : Memory) (n : Nat) (x ax : UInt64) (z : Bool) :
    let d := x.toNat / 128
    execute m (n + 3) (entry x ax z) =
      execute m n ⟨if d == 0 then 32 else 11, 8, d, 1, d == 0⟩ := by
  let d := x.toNat / 128
  have hd : d < 2^64 := Nat.lt_of_le_of_lt (Nat.div_le_self ..) x.toNat_lt
  calc
    _ = execute m (n + 2) ⟨4, 8, d, ax.toNat, d == 0⟩ :=
      next m _ _ _ 4 2 x.toNat_lt ax.toNat_lt (checked.shift0 ..).2
    _ = execute m (n + 1) ⟨9, 8, d, 1, d == 0⟩ := next m _ _ _ 5 0 hd ax.toNat_lt (checked.move4 ..).2
    _ = _ := branch m n d 1 hd (by decide) _ false

private theorem body (m : Memory) (n d a : Nat) (hd : d < 2^64) (lo : 1 ≤ a) (hi : a ≤ 9) :
    let q := d / 128
    execute m (n + 3) ⟨16, 8, d, a, false⟩ =
      execute m n ⟨if q == 0 then 25 else 16, 8, q, a + 1, q == 0⟩ := by
  have ha : a + 1 < 2^64 := by omega
  calc
    _ = execute m (n + 2) ⟨19, 8, d, a + 1, false⟩ :=
      next m _ _ _ 3 0 hd (by change a < _; omega) (checked.add16 d a false lo hi).2
    _ = execute m (n + 1) ⟨23, 8, d / 128, a + 1, d / 128 == 0⟩ :=
      next m _ _ _ 4 2 hd ha (checked.shift19 ..).2
    _ = _ := branch m n _ _ (Nat.lt_of_le_of_lt (Nat.div_le_self ..) hd) ha _ true

/-- The invariant bounds both the remaining digits and all table lookups. -/
private theorem loop (m : Memory) (target n k d a : Nat) (link : Linked m target)
    (hd : d < 2^64) (nz : d ≠ 0) (fits : d < 128^k) (lo : 1 ≤ a) (room : a + k ≤ 10) :
    execute m (n + 3*k + 1) ⟨16, 8, d, a, false⟩ =
      .ok ⟨target, 16, 0, a + groups k d, true⟩ := by
  induction k generalizing a d with
  | zero => simp only [Nat.pow_zero] at fits; omega
  | succ k ih =>
    have part := body m (n + 3*k + 1) d a hd lo (by omega)
    change execute m (n + 3*(k+1) + 1) _ = _ at part
    rw [part, groups]
    by_cases small : d < 128
    · have zero : d / 128 = 0 := by omega
      simp only [zero, small, beq_self_eq_true, ↓reduceIte]
      exact pop m (n + 3*k) target 25 (a+1) (.inl rfl) link (by omega)
    · have more : (d / 128 == 0) = false := by simp; omega
      rw [Nat.pow_succ] at fits
      simp only [more, small, Bool.false_eq_true, ↓reduceIte, ← Nat.add_assoc]
      exact ih _ _ (by omega) (by omega) (by omega) (by omega) (by omega)

public theorem retired (m : Memory) (target n : Nat) (link : Linked m target)
    (x ax : UInt64) (z : Bool) :
    execute m (n + 32) (entry x ax z) =
      .ok ⟨target, 16, 0, groups 10 x.toNat, true⟩ := by
  have part := start m (n + 29) x ax z
  change execute m (n + 32) _ = _ at part
  rw [part, groups]
  by_cases small : x.toNat < 128
  · have zero : x.toNat / 128 = 0 := by omega
    simp only [zero, small, beq_self_eq_true, ↓reduceIte]
    exact pop m (n + 28) target 32 1 (.inr rfl) link (by decide)
  · have more : (x.toNat / 128 == 0) = false := by simp; omega
    simp only [more, small, Bool.false_eq_true, ↓reduceIte]
    have bound := x.toNat_lt
    have hd : x.toNat / 128 < 2^64 := by omega
    have nop : execute m (n + 29) ⟨11, 8, x.toNat / 128, 1, false⟩ =
        execute m (n + 28) ⟨16, 8, x.toNat / 128, 1, false⟩ :=
      next m _ _ _ 5 0 hd (by change 1 < 2^64; decide) (checked.nop11 ..).2
    rw [nop]
    exact loop m target n 9 _ 1 link hd (by omega) (by omega) (by decide) (by decide)

public theorem groups_le (k d : Nat) : groups k d ≤ k := by
  induction k generalizing d with
  | zero => exact Nat.le_refl 0
  | succ k ih => have := ih (d / 128); rw [groups]; split <;> omega

public theorem stable (m : Memory) (f extra : Nat) (s t : Registers)
    (success : execute m f s = .ok t) : execute m (extra + f) s = .ok t := by
  induction f generalizing s with
  | zero => cases success
  | succ f ih =>
    rw [Nat.add_succ, execute]
    rw [execute] at success
    cases h : step m s with
    | error e => rw [h] at success; cases success
    | ok r =>
      rw [h] at success
      cases r with
      | next u => exact ih u success
      | returned u => exact success

public theorem count_mono (x y : UInt64) (h : x.toNat ≤ y.toNat) :
    (Varint.measured x).toNat ≤ (Varint.measured y).toNat := by
  obtain ⟨_, _, _, low⟩ := Varint.group_count x
  obtain ⟨pos, _, high, _⟩ := Varint.group_count y
  apply Classical.byContradiction
  intro bad
  have := low (by omega)
  have powers : 128 ^ (Varint.measured y).toNat ≤ 128 ^ ((Varint.measured x).toNat - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Recover the individual data wires used when specializing RET. -/
public theorem bytes (m : Memory) (as : List Nat) (v : Nat) (loaded : readLE m as = some v)
    (i : Nat) (index : i < as.length) :
    ∃ b, m as[i] = some b ∧ b.toNat = v / 256^i % 256 := by
  induction as generalizing i v with
  | nil => cases index
  | cons a as ih =>
    cases hb : m a with
    | none => simp [readLE, hb] at loaded
    | some b =>
      cases hr : readLE m as with
      | none => simp [readLE, hb, hr] at loaded
      | some w =>
        simp [readLE, hb, hr] at loaded
        have bound := b.toNat_lt
        cases i with
        | zero =>
          refine ⟨b, hb, ?_⟩
          simp only [Nat.pow_zero, Nat.div_one]
          omega
        | succ j =>
          have high : v / 256 = w := by omega
          rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, high]
          exact ih w hr j (by simpa using index)

end Silmaril.Machine.Ghidra.Oracle.Proofs
