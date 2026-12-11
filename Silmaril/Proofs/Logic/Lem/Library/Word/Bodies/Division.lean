module
public import Silmaril.Logic.Lem.Library.Word.Bodies.Division
public import Silmaril.Logic.Lem.Library.Word.Transfer.Defs
public import Silmaril.Logic.Lem.Library.Word.Laws
public import Silmaril.Logic.Lem.Library.Numbers.Thms
import all Silmaril.Logic.Lem.Library.Word.Bodies.Context

public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies.Division.Proofs
open Core Transfer
open scoped Shallow
set_option maxRecDepth 60000

private theorem near_ne {n} (pos : 0 < n) (i : Int) :
    BitVec.ofInt n (i - 1) ≠ BitVec.ofInt n i := by
  intro eq
  have h := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofInt] at h
  have e : (i - 1) % (2^n : Nat) = i % (2^n : Nat) := by
    have p : (↑(2^n : Nat) : Int) ≠ 0 := by have := Nat.two_pow_pos n; omega
    have := Int.emod_nonneg i p
    have := Int.emod_nonneg (i-1) p
    omega
  have d : (↑(2^n : Nat) : Int) ∣ i - (i-1) := by
    apply Int.dvd_of_emod_eq_zero
    rw [Int.sub_emod, e, Int.sub_self, Int.zero_emod]
  have big : (1 : Nat) < 2^n := Nat.one_lt_pow (by omega) (by decide)
  rw [show i - (i-1) = 1 by omega] at d
  have := Int.le_of_dvd (by decide) d
  omega

private theorem agreement {n} (pos : 0 < n) (a b : Int) (nonzero : b ≠ 0) :
    BitVec.ofInt n (a.fdiv b) = BitVec.ofInt n (a.tdiv b) ↔
      b ∣ a ∨ (0 ≤ a ↔ 0 ≤ b) := by
  rw [Int.fdiv_eq_tdiv]
  by_cases d : b ∣ a
  · simp [d]
  have sg : b.sign = if 0 ≤ b then 1 else -1 := by
    split <;> simp_all [Int.sign_eq_one_iff_pos, Int.sign_eq_neg_one_iff_neg]
    omega
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;> simp [d, ha, hb, sg, near_ne pos]

variable {base} (s : Representation.Shapes (Scalar.types base)) (p : Numbers.Profile) (d : Division)

theorem run_eq : d.run s p = binary s p.target (d.op p) := by cases d <;> lem_rfl

theorem project_eq {n} (pos : 0 < n) (x y : BitVec n) :
    project s p.target n (d.run s p (represent s p.target x) (represent s p.target y)) =
      BitVec.ofInt n (d.op p x.toInt y.toInt) := by
  have hx := BitSeq.fromInteger_finite x.toInt pos
  have hy := BitSeq.fromInteger_finite y.toInt pos
  unfold project represent
  erw [run_eq, writeSeq_eq, writeSeq_eq, binary_finite _ _ _ _ _ hx.1 hy.1 (by simpa),
    hx.2, hy.2, BitVec.ofInt_toInt, BitVec.ofInt_toInt, max_self, BitVec.ofInt_toInt]

theorem machine_iff {n} (pos : 0 < n) (x y : BitVec n) (nz : y.toInt ≠ 0) :
    project s p.target n (quot.run s p (represent s p.target x) (represent s p.target y)) =
        Arithmetic.signedDivide.run x y ↔
      y.toInt ∣ x.toInt ∨ (0 ≤ x.toInt ↔ 0 ≤ y.toInt) := by
  have h : p.quotient x.toInt y.toInt = x.toInt.fdiv y.toInt := by
    cases p <;> simp [Numbers.Profile.quotient, nz]
  rw [project_eq s p quot pos, Arithmetic.correct, Arithmetic.spec, op, h]
  exact agreement pos _ _ nz

theorem machine_zero_iff {n} (pos : 0 < n) (x : BitVec n) :
    project s p.target n (quot.run s p (represent s p.target x) (represent s p.target (0 : BitVec n))) =
        Arithmetic.signedDivide.run x 0 ↔
      (↑(2^n : Nat) : Int) ∣ p.quotient x.toInt 0 := by
  erw [project_eq s p quot pos, (division_zero x).2.1, op, BitVec.toInt_zero]
  erw [← BitVec.toNat_inj, BitVec.toNat_ofInt, BitVec.toNat_zero, Int.dvd_iff_emod_eq_zero]
  have h : (↑(2^n : Nat) : Int) ≠ 0 := by have := Nat.two_pow_pos n; omega
  have := Int.emod_nonneg (p.quotient x.toInt 0) h
  omega

/-- Untagged encodings expose every integer input and result. -/
theorem binary_inj (f g : Int → Int → Int) : BitSeq.binary f = BitSeq.binary g ↔ f = g := by
  refine ⟨fun he => ?_, fun h => congrArg BitSeq.binary h⟩
  funext a b
  let x := BitSeq.fromInteger none a
  let y := BitSeq.fromInteger none b
  have h : x.len = none ∨ y.len = none := .inl (by cases a <;> rfl)
  have e := congrArg (fun k => (k x y).toInteger) he
  rw [BitSeq.binary_unbounded f x y h, BitSeq.binary_unbounded g x y h] at e
  simpa only [x, y, BitSeq.fromInteger_unbounded] using e

theorem operator_iff (q r : Int → Int) :
    d.op (.hol q r) = d.op .isabelle ↔ (match d with | .quot => q = fun _ => 0 | .rem => r = id) := by
  cases d <;> constructor
  · intro h; funext a
    simpa [op, Numbers.Profile.quotient] using congrFun (congrFun h a) 0
  · intro h; funext a b
    by_cases e : b = 0 <;> simp [op, Numbers.Profile.quotient, h, e]
  · intro h; funext a
    simpa [op, Numbers.Profile.remainder] using congrFun (congrFun h a) 0
  · intro h; funext a b
    by_cases e : b = 0 <;> simp [op, Numbers.Profile.remainder, h, e]

end Silmaril.Logic.Lem.Library.Word.Bodies.Division.Proofs
