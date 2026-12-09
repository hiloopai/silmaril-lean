module

public import Paths.Observation

/-! Kernel checks for the partition, invocation adapter, symbolic scalar
    substitution and byte extraction. This file is not imported by the executable. -/

public section

open Silmaril.Machine.BNIL BnilVarint

namespace Paths

theorem covers (x : UInt64) :
    ∃ i ∈ List.range 10, cut i ≤ x.toNat ∧ x.toNat < cut (i+1) := by
  have h : ∀ n : Nat, x.toNat < cut n →
      ∃ i ∈ List.range n, cut i ≤ x.toNat ∧ x.toNat < cut (i+1) := by
    intro n
    induction n with
    | zero => simp [cut]
    | succ n ih =>
      intro hn
      by_cases inside : cut n ≤ x.toNat
      · exact ⟨n, List.mem_range.mpr (by omega), inside, hn⟩
      obtain ⟨i, hi, h⟩ := ih (by omega)
      exact ⟨i, List.mem_range.mpr (Nat.lt_succ_of_lt (List.mem_range.mp hi)), h⟩
  exact h 10 (by rw [show cut 10 = 2^64 by decide]; exact x.toNat_lt)

theorem adapter (x : UInt64) (direct : Bool) :
    invocations fixtureABI fixtureLayout x direct =
    [⟨0, if direct then 1 else 0, [4096, x, 16384]⟩,
     ⟨1, 2, [4096, 8192, 16384]⟩, ⟨2, 3, [x, 16384]⟩] := rfl

theorem fixedLayout :
    layout = ⟨[⟨4096, 9⟩, ⟨8192, 8⟩, ⟨16374, 10⟩]⟩ ∧ layout.valid = true :=
  ⟨rfl, by decide⟩

private theorem fullMask (v : UInt64) : mask 64 v = v := by
  change v &&& (~~~(0 : UInt64)) = v
  simp

/-- Every successful symbolic read has the original width and semantics
    whenever the referenced slots denote the source values. -/
theorem subst_sound (vs : Slots) (concrete : Array (Option UInt64)) (x : UInt64)
    (agree : ∀ (i : Nat) e, vs[i]?.join = some e →
      ∃ v, concrete[i]? = some (some v) ∧ atInput x e = .ok v)
    (e r : Expr) (h : subst vs e = some r) :
    r.width = e.width ∧ ∃ v, atInput x r = .ok v ∧ eval concrete e = .ok v := by
  induction e generalizing r with
  | literal w n => simp [subst] at h; subst r; exact ⟨rfl, mask w n, rfl, rfl⟩
  | var w i =>
    cases hv : vs[i]?.join with
    | none => simp [subst, hv] at h
    | some a =>
      obtain ⟨v, hc, ha⟩ := agree i a hv
      simp [subst, hv] at h
      subst r
      unfold atInput at *
      refine ⟨rfl, mask w v, ?_, ?_⟩
      · simp only [eval, word, ha, fullMask, bind, Except.bind, pure, Except.pure]; rfl
      · simp [eval, hc, pure, Except.pure]
  | cast k w a ih =>
    cases ha : subst vs a with
    | none => simp [subst, ha] at h
    | some u =>
      simp [subst, ha] at h
      subst r
      obtain ⟨hw, y, he, hc⟩ := ih u ha
      unfold atInput at *
      refine ⟨rfl, mask w (if k == .sext then signExtend a.width y else y), ?_, ?_⟩ <;>
        simp only [eval, hw, he, hc, bind, Except.bind, pure, Except.pure]
  | binary op a b ia ib =>
    cases ha : subst vs a with
    | none => simp [subst, ha] at h
    | some u =>
      cases hb : subst vs b with
      | none => simp [subst, ha, hb] at h
      | some v =>
        simp [subst, ha, hb] at h
        subst r
        obtain ⟨hw, y, hy, hc⟩ := ia u ha
        obtain ⟨_, z, hz, hd⟩ := ib v hb
        unfold atInput at *
        refine ⟨by simp only [Expr.width, hw], evalBinary op a.width y z, ?_, ?_⟩ <;>
          simp only [eval, hw, hy, hz, hc, hd, bind, Except.bind, pure, Except.pure]
  | unary | select => simp [subst] at h

/-- The symbolic scatter agrees with the production little-endian byte operation. -/
theorem byte_sound (e : Expr) (x v : UInt64) (h : atInput x e = .ok v)
    (i : Nat) (hi : i < 8) :
    atInput x (byte e i) = .ok (byteAt .little 8 i v).toUInt64 := by
  have small : ¬ (8*i).toUInt64.toNat ≥ 64 := by
    simp only [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by change 8*i < 2^64; omega)]
    omega
  unfold atInput at *
  simp only [byte, eval, word, lit, bind, Except.bind, pure, Except.pure, h, fullMask,
    evalBinary, Expr.width, byteAt, byteShift, Nat.mul_comm i 8]
  change Except.ok (ε := String) (mask 8 (shift .lshr 64 v (8*i).toUInt64)) = .ok _
  simp only [shift, ite_eq_right small, Except.ok.injEq]
  change mask 8 (v >>> (8*i).toUInt64) = _
  generalize v >>> (8 * i).toUInt64 = a
  change a &&& 255 = a.toUInt8.toUInt64
  rw [UInt64.toNat_inj.symm, UInt64.toNat_and, UInt64.toUInt64_toUInt8, UInt64.toNat_mod]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8

end Paths
