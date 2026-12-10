module

public import Silmaril.Logic.Lem.Library.Numbers.Fields.Thms
public import Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Kernel replay of the ordinary real-valued definitions in Num -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Fields.Examples
open Core Elaboration
open scoped Shallow

-- The ordinary definition is inferred from its body. Export at the
-- exact source scheme. No primitive for integerSqrt is installed.
def roots := lem_files% ["num.lem" => "
type integer
type real
val realFromNumeral : numeral -> real
val realFromInteger : integer -> real
val realLess : real -> real -> bool
val realLessEqual : real -> real -> bool
val realGreater : real -> real -> bool
val realGreaterEqual : real -> real -> bool
val realAdd : real -> real -> real
val realMinus : real -> real -> real
val realMult : real -> real -> real
val realDiv : real -> real -> real
let realFromFrac n d = realDiv (realFromInteger n) (realFromInteger d)
val realSqrt : real -> real
val realCeiling : real -> integer
val realFloor : real -> integer
let integerSqrt i = realFloor (realSqrt (realFromInteger i))"]

noncomputable section
variable (p : Profile) (invZero : p.choice Rat) (empty : p.choice ℝ)

abbrev base := FixedTypes.extend (Rational.extend (Fields.extend .unit))
def lib := Fields.catalogue p invZero empty .unit
def joined := (lib p invZero empty).rules.union (Adapter.rules p.target base) rfl
def hooks := ((lib p invZero empty).adapter.combine (Adapter.adapter p.target base) rfl).hooks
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

abbrev fractionScheme : Scheme := ⟨0, .arr Scalar.integer (.arr Scalar.integer Fields.ty)⟩
def fractionRef := (Shallow.value? (imported p invZero empty).development ["Num", "realFromFrac"]
  fractionScheme).get (by cases p <;> lem_rfl)
def fraction : Int → Int → ℝ := (fractionRef p invZero empty).apply Fin.elim0

theorem fraction_eq (n d : Int) : fraction p invZero empty n d = (n : ℝ) / (d : ℝ) := by
  cases p <;> lem_rfl

end
end Silmaril.Logic.Lem.Library.Numbers.Fields.Examples
