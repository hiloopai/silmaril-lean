module

public import Silmaril.Calculi.ForspTypedCategory.Defs
public import Silmaril.Calculi.ForspTyped.Examples.Defs

/-! # Allocation, lexical history and higher-order composition -/

@[expose] public section
namespace Silmaril.Calculi.ForspTypedCategory.Examples

open CategoryTheory ForspTyped
open ForspTyped.Examples (one functions unary)

abbrev start := Interface.empty
abbrev number := Interface.empty one

def direct (n : Int64) : start ⟶ number := present (.num n)

/-- `'() n cons car` returns the same number after allocating a pair. -/
def viaPair (n : Int64) : start ⟶ number :=
  present (.seq (.quote .nil) (.seq (.num n) (.seq (.op .cons) (.op .car))))

abbrev history := (start.bind "x" .num (by decide)).bind "x" .num (by decide)

/-- `n $x 7 $x`. No typed reference can reach the first binding. -/
def shadow (n : Int64) : start ⟶ history :=
  present (.seq (.num n) (.seq (.bind "x" (by decide)) (.seq (.num 7) (.bind "x" (by decide)))))

abbrev endofunction := Interface.empty ForspTyped.Examples.functions
abbrev captured := endofunction.bind "f" unary (by decide)

/-- The arrow `$f (f f)` takes and returns a unary function. -/
def twice : endofunction ⟶ captured := present ForspTyped.Examples.twice

def double : number ⟶ number := present (.seq (.num 2) (.op .mul))

/-- Close double, then pass it through a higher-order Forsp program. -/
def four : start ⟶ captured := Arrow.thunk double .nil ≫ twice

abbrev rebound := (captured.withStack one).bind "f" unary (by decide)

/-- `(2 *) $f (f f) $f n f`. The caller rebinds the name that the
returned function captured. Both inner calls still use double. -/
def applyFour (n : Int64) : start ⟶ rebound :=
  four ≫ present (.seq (.bind "f" (by decide)) (.seq (.num n) (.call .here)))

end Silmaril.Calculi.ForspTypedCategory.Examples
