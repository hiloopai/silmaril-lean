module

public import Silmaril.Logic.Lem.Library.Numbers.Sites.Thms
public import Silmaril.Logic.Lem.Library.Numbers.Decimal.Thms
public import Silmaril.Logic.Lem.Library.Adapter.Thms
public import Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Kernel replay of the four HOL4 primitives in Num_extra -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Extra
open Core Elaboration Decimal
open scoped Shallow

def files := lem_files% ["num.lem" => "type natural type integer", "num_extra.lem" => "
open import Num
open import {hol} `ASCIInumbersTheory`
val naturalOfString : string -> natural
declare hol target_rep function naturalOfString = `toNum`
val integerDiv_t: integer -> integer -> integer
declare hol target_rep function integerDiv_t = `$/`
val integerRem_t: integer -> integer -> integer
declare hol target_rep function integerRem_t = `$%`
val integerRem_f: integer -> integer -> integer
declare hol target_rep function integerRem_f = `$%`"]

variable (q r : Int → Int)

def lib := catalogue (.hol q r) .unit
def joined :=
  let C := lib q r
  (Sites.rules C).union (C.rules.union (Adapter.rules .hol (FixedTypes.extend .unit)) rfl) rfl
def hooks :=
  let C := lib q r
  let values := C.adapter.combine (Adapter.adapter .hol (FixedTypes.extend .unit)) rfl
  ((Sites.adapter C (types .unit)).combine values rfl).hooks
def imported := Shallow.Parsed.link files (joined q r) (types .unit) (hooks q r) (by lem_rfl)
abbrev scheme : Scheme := ⟨0, .arr Scalar.string Scalar.natural⟩
def ref := (Shallow.value? (imported q r).development ["Num_extra", "naturalOfString"] scheme).get (by lem_rfl)
def naturalOfString : List UInt8 → Nat := (ref q r).apply Fin.elim0

theorem naturalOfString_eq : naturalOfString q r = toNum := by lem_rfl

theorem signed_iff (s : List UInt8) :
    (∀ z, Decimal.isabelle z s = signed s (naturalOfString q r (magnitude s))) ↔
      ∀ c ∈ magnitude s, Digit c := by
  rw [naturalOfString_eq]
  exact agrees_iff s

theorem fixed_signed_iff (z : Int) (s : List UInt8) :
    Decimal.isabelle z s = signed s (naturalOfString q r (magnitude s)) ↔
      ∀ c ∈ magnitude s, Digit c ∨ ((unhex c % 10 : Nat) : Int) = z := by
  rw [naturalOfString_eq]
  exact fixed_iff z s

theorem scalar_signed_iff (base : TypeModel) (s : List UInt8) :
    let failure := Adapter.Symbol.failwith.instanceValue base (fun _ => Scalar.integer)
      Fin.elim0 "integerOfChar: unexpected character".toUTF8.data.toList
    Decimal.isabelle failure s = signed s (naturalOfString q r (magnitude s)) ↔
      ∀ c ∈ magnitude s, Digit c ∨ unhex c % 10 = 0 := by
  rw [naturalOfString_eq]
  exact scalar_iff s

example : Decimal.hol "-4096".toUTF8.data.toList = -4096 := by decide +kernel

example (z : Int) : Decimal.isabelle z "-4096".toUTF8.data.toList = -4096 := by
  rw [(agrees_iff _).mpr (by decide +kernel) z]
  decide +kernel

example (z : Int) : Decimal.isabelle z [45] = 0 ∧ Decimal.isabelle z [] = 0 := ⟨rfl, rfl⟩

example : Decimal.isabelle 0 "f?A1".toUTF8.data.toList = 1 ∧
    Decimal.hol "f?A1".toUTF8.data.toList = 5001 := by decide +kernel

/-- No choice of the value for one failed character match makes this
string agree. HOL4 reads 'f' and '?' as different decimal residues. -/
theorem malformed (z : Int) :
    Decimal.isabelle z "f?A1".toUTF8.data.toList ≠ Decimal.hol "f?A1".toUTF8.data.toList := by
  change Decimal.isabelle z [102, 63, 65, 49] ≠ Decimal.hol [102, 63, 65, 49]
  rw [Ne, fixed_iff]
  simp [magnitude, Digit, unhex]; omega

abbrev intBinary : Scheme := ⟨0, binary Scalar.integer⟩
def divT : Int → Int → Int :=
  ((Shallow.value? (imported q r).development ["Num_extra", "integerDiv_t"] intBinary).get
    (by lem_rfl)).apply Fin.elim0
def remT : Int → Int → Int :=
  ((Shallow.value? (imported q r).development ["Num_extra", "integerRem_t"] intBinary).get
    (by lem_rfl)).apply Fin.elim0
def remF : Int → Int → Int :=
  ((Shallow.value? (imported q r).development ["Num_extra", "integerRem_f"] intBinary).get
    (by lem_rfl)).apply Fin.elim0

theorem divT_eq : divT q r = (Profile.hol q r).quotient := by lem_rfl
theorem remT_eq : remT q r = (Profile.hol q r).remainder := by lem_rfl
theorem remF_eq : remF q r = remT q r := by lem_rfl

/-- Both names ending in _t use the floor operations. -/
theorem division_iff (x y d m : Int) (hy : y ≠ 0) :
    (divT q r x y = d ∧ remT q r x y = m) ↔
      x = d * y + m ∧ (if 0 < y then 0 ≤ m ∧ m < y else y < m ∧ m ≤ 0) := by
  rw [divT_eq, remT_eq]
  exact (Profile.hol q r).division_iff x y d m hy

theorem at_zero (x : Int) : divT q r x 0 = q x ∧ remF q r x 0 = r x := by
  rw [remF_eq, divT_eq, remT_eq]
  exact hol_zero q r x

example : divT q r (-7) 3 = -3 ∧ remT q r (-7) 3 = 2 :=
  (division_iff q r _ _ _ _ (by decide)).mpr (by decide)

end Silmaril.Logic.Lem.Library.Numbers.Extra
