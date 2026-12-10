module

public import Silmaril.Logic.Lem.Library.Numbers.Fields.Thms
public import Silmaril.Logic.Lem.Library.Numbers.Sites.Defs
public import Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Kernel replay of the ordinary real-valued definitions in Num -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Fields.Examples
open Core Elaboration
open scoped Shallow

-- Both ordinary bodies are checked at their declared schemes.
def roots := lem_files% ["num.lem" => "
type integer
declare isabelle target_rep type integer = `int`
declare hol      target_rep type integer = `int`
type real
declare isabelle target_rep type real = `real`
declare hol      target_rep type real = `real`
val realFromNumeral : numeral -> real
declare isabelle target_rep function realFromNumeral n = (``n : real)
declare hol      target_rep function realFromNumeral n = (`real_of_num` n)
val realFromInteger : integer -> real
declare isabelle target_rep function realFromInteger n = (`real_of_int` n)
declare hol      target_rep function realFromInteger n = (`real_of_int` n)
val realLess : real -> real -> bool
val realLessEqual : real -> real -> bool
val realGreater : real -> real -> bool
val realGreaterEqual : real -> real -> bool
declare hol      target_rep function realLess = infix `<`
declare isabelle target_rep function realLess = infix `<`
declare hol      target_rep function realLessEqual = infix `<=`
declare isabelle target_rep function realLessEqual = infix `\\<le>`
declare hol      target_rep function realGreater = infix `>`
declare isabelle target_rep function realGreater = infix `>`
declare hol      target_rep function realGreaterEqual = infix `>=`
declare isabelle target_rep function realGreaterEqual = infix `\\<ge>`
val realAdd : real -> real -> real
declare hol      target_rep function realAdd = infix `+`
declare isabelle target_rep function realAdd = infix `+`
val realMinus : real -> real -> real
declare hol      target_rep function realMinus = infix `-`
declare isabelle target_rep function realMinus = infix `-`
val realMult : real -> real -> real
declare hol      target_rep function realMult = infix `*`
declare isabelle target_rep function realMult = infix `*`
val realDiv : real -> real -> real
declare hol      target_rep function realDiv = infix `/`
declare isabelle target_rep function realDiv = infix `div`
val realFromFrac : integer -> integer -> real
let realFromFrac n d = realDiv (realFromInteger n) (realFromInteger d)
val realSqrt : real -> real
declare hol      target_rep function realSqrt = `sqrt`
declare isabelle target_rep function realSqrt = `sqrt`
val realCeiling : real -> integer
declare isabelle target_rep function realCeiling = `ceiling`
declare hol      target_rep function realCeiling = `clg`
val realFloor : real -> integer
declare isabelle target_rep function realFloor = `floor`
declare hol      target_rep function realFloor = `flr`
val integerSqrt : integer -> integer
let integerSqrt i = realFloor (realSqrt (realFromInteger i))"]

noncomputable section
variable (p : Profile) (invZero : p.choice Rat) (empty : p.choice ℝ)

abbrev base := FixedTypes.extend (Rational.extend (Fields.extend .unit))
def lib := Fields.catalogue p invZero empty .unit
def joined :=
  let C := lib p invZero empty
  (Sites.rules C).union (C.rules.union (Adapter.rules p.target base) rfl) rfl
def hooks :=
  let C := lib p invZero empty
  let values := C.adapter.combine (Adapter.adapter p.target base) rfl
  ((Sites.adapter C (Fields.types .unit)).combine values rfl).hooks
def imported := Shallow.Parsed.link roots (joined p invZero empty) (Fields.types .unit)
  (hooks p invZero empty) (by cases p <;> lem_rfl)
abbrev scheme : Scheme := ⟨0, .arr Scalar.integer Scalar.integer⟩
def op := (Shallow.value? (imported p invZero empty).development ["Num", "integerSqrt"] scheme).get
  (by cases p <;> lem_rfl)
def root : Int → Int := (op p invZero empty).apply Fin.elim0

theorem computation (i : Int) :
    root p invZero empty i = ⌊Fields.sqrt p empty (i : ℝ)⌋ := by cases p <;> lem_rfl

theorem root_iff {i k : Int} (hi : 0 ≤ i) (hk : 0 ≤ k) :
    root p invZero empty i = k ↔ k ^ 2 ≤ i ∧ i < (k + 1) ^ 2 := by
  rw [computation, Fields.integerSqrt_iff p empty hi hk]

theorem root_five : root p invZero empty 5 = 2 :=
  (root_iff p invZero empty (by decide) (by decide)).mpr (by decide)

/-- Evaluate the actual ordinary source definition, at every integer input. -/
theorem root_eq (i : Int) :
    root p invZero empty i = integerRoot p (negativeValue p empty) i := by
  rw [computation, floor_sqrt]

theorem root_agrees_iff (q r : Int → Int) (z : Rat) (v : ℝ) (i : Int) :
    root (.hol q r) z v i = root .isabelle () () i ↔
      0 ≤ i ∨ (⌊v⌋ < 0 ∧ (⌊v⌋ + 1) ^ 2 < -i ∧ -i ≤ ⌊v⌋ ^ 2) := by
  rw [root_eq, root_eq]
  exact integerRoot_agrees_iff q r ⌊v⌋ i

/-- No single HOL4 choice reproduces even these two Isabelle results. -/
theorem root_distinct (q r : Int → Int) (z : Rat) (v : ℝ) :
    root (.hol q r) z v ≠ root .isabelle () () := by
  have same : root (.hol q r) z v (-1) = root (.hol q r) z v (-2) := by rw [root_eq, root_eq]; rfl
  intro h; rw [h, root_eq, root_eq] at same
  exact (by decide +kernel : integerRoot .isabelle () (-1) ≠ integerRoot .isabelle () (-2)) same

abbrev fractionScheme : Scheme := ⟨0, .arr Scalar.integer (.arr Scalar.integer Fields.ty)⟩
def fractionRef := (Shallow.value? (imported p invZero empty).development ["Num", "realFromFrac"]
  fractionScheme).get (by cases p <;> lem_rfl)
def fraction : Int → Int → ℝ := (fractionRef p invZero empty).apply Fin.elim0

theorem fraction_eq (n d : Int) : fraction p invZero empty n d = (n : ℝ) / (d : ℝ) := by
  cases p <;> lem_rfl

end
end Silmaril.Logic.Lem.Library.Numbers.Fields.Examples
