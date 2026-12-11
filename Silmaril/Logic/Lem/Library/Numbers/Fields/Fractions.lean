module

public import Silmaril.Logic.Lem.Library.Numbers.Fields.Thms
public import Silmaril.Logic.Lem.Library.Numbers.Sites.Defs
public import Silmaril.Logic.Lem.Classes.Adapter.Defs
public import Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # The ordinary fraction constructor and its selected prover printers -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Rational.Examples
open Core Elaboration
open scoped Shallow

-- Preserve the space before the newline inside the original class declaration.
def source := lem_files% ["num.lem" => "
class ( NumDivision 'a )\x20
  val (/) [`numDivision`] : 'a -> 'a -> 'a
end
type int
type integer
type rational
val rationalFromInt : int -> rational
declare isabelle target_rep function rationalFromInt n = (`Fract` n (1 : integer))
declare hol      target_rep function rationalFromInt n = (`rat_of_int` n)
val rationalDiv : rational -> rational -> rational
declare hol      target_rep function rationalDiv = infix `/`
declare isabelle target_rep function rationalDiv = infix `div`
instance ( NumDivision rational )
  let (/) = rationalDiv
end
val rationalFromFrac : int -> int -> rational
let rationalFromFrac n d = (rationalFromInt n) / (rationalFromInt d)
declare isabelle target_rep function rationalFromFrac n d = (`Fract` n d)
declare hol      target_rep function rationalFromFrac n d = (`rat_cons` n d)
val rationalNumerator : rational -> integer
declare isabelle target_rep function rationalNumerator r = (`fst` (`quotient_of` r))
declare hol      target_rep function rationalNumerator r = (`Numerator` r)
val rationalDenominator : rational -> integer
declare isabelle target_rep function rationalDenominator r = (`snd` (`quotient_of` r))
declare hol      target_rep function rationalDenominator r = (`Denominator` r)"]

abbrev D := Rational.types .unit
abbrev base := FixedTypes.extend (Rational.extend .unit)
variable (p : Profile) (z : p.choice Rat)
def lib := Rational.catalogue p z .unit
def policy := (Sites.rules (lib p z)).union
  ((lib p z).rules.union ((Classes.Adapter.rules p.target).union (Adapter.rules p.target base) rfl) rfl) rfl
def hooks : Hooks (some (policy p z)) D :=
  let cls := (Classes.Adapter.adapter p.target D).combine (Adapter.adapter p.target base) rfl
  ((Sites.adapter (lib p z) D).combine ((lib p z).adapter.combine cls rfl) rfl).hooks

def imported := Shallow.Parsed.link source (policy p z) D (hooks p z) (by cases p <;> lem_rfl)

abbrev scheme : Scheme := ⟨0, .arr Scalar.int (.arr Scalar.int ty)⟩
def ref := (Shallow.value? (imported p z).development ["Num", "rationalFromFrac"] scheme).get
  (by cases p <;> lem_rfl)
def fraction : Int → Int → Rat := (ref p z).apply Fin.elim0

abbrev projection : Scheme := ⟨0, .arr ty Scalar.integer⟩
def numerator : Rat → Int :=
  ((Shallow.value? (imported p z).development ["Num", "rationalNumerator"] projection).get
    (by cases p <;> lem_rfl)).apply Fin.elim0
def denominator : Rat → Int :=
  ((Shallow.value? (imported p z).development ["Num", "rationalDenominator"] projection).get
    (by cases p <;> lem_rfl)).apply Fin.elim0

theorem computation (n d : Int) :
    fraction p z n d = Rational.divide p z (Rat.ofInt n) (Rat.ofInt d) := by cases p <;> lem_rfl

theorem numerator_eq (x : Rat) : numerator p z x = x.num := by cases p <;> lem_rfl

theorem denominator_eq (x : Rat) : denominator p z x = Int.ofNat x.den := by cases p <;> lem_rfl

/-- The imported constructor on the two reduced projections always returns its input. -/
theorem reconstruct (x : Rat) :
    fraction p z (numerator p z x) (denominator p z x) = x := by
  rw [computation, numerator_eq, denominator_eq, Rational.reconstruct]

theorem isabelle_printer (n d : Int) : fraction .isabelle () n d = Rat.divInt n d := by
  rw [computation, isabelle_fraction]

theorem hol_printer_iff (q r : Int → Int) (v : Rat) (n d : Int) :
    fraction (.hol q r) v n d = holCons v n d ↔ d ≠ 0 ∨ v = 0 ∨ n = 1 := by
  rw [computation, hol_fraction_iff]

/-- A printer agreeing with every call forces the value of the reciprocal at zero. -/
theorem hol_printer_all_iff (q r : Int → Int) (v : Rat) :
    (∀ n d, fraction (.hol q r) v n d = holCons v n d) ↔ v = 0 := by
  constructor
  · intro h; simpa using (hol_printer_iff q r v 0 0).mp (h 0 0)
  · intro h n d; exact (hol_printer_iff q r v n d).mpr (.inr (.inl h))

end Silmaril.Logic.Lem.Library.Numbers.Rational.Examples
