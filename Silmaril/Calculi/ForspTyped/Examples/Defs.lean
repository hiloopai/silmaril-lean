module

public import Silmaril.Calculi.ForspTyped.Defs

/-!
# Executable simply typed Forsp

The comments give the surface spellings of the typed programs.
-/

@[expose] public section
namespace Silmaril.Calculi.ForspTyped.Examples

open Code

local infixr:60 " ▷ " => Code.seq

abbrev one := Shape.cons .num .nil
abbrev unary := Ty.fn one one

/-- `6 $x (^x *) $times 9 $x 7 times x`. -/
def shadow : Code [] .nil [("x", .num), ("times", unary), ("x", .num)] (.cons .num one) :=
  num 6 ▷ bind "x" (by decide) ▷
  thunk (get .here ▷ op .mul) ▷ bind "times" (by decide) ▷
  num 9 ▷ bind "x" (by decide) ▷
  num 7 ▷ call (.there (by decide) .here) ▷ word .here (by decide)

abbrev functions := Shape.cons unary .nil

/-- `$f (f f)`. The returned thunk retains the argument function. -/
def twice : Code [] functions [("f", unary)] functions :=
  bind "f" (by decide) ▷ thunk (call .here ▷ call .here)

/-- `($f (f f)) $twice (2 *) twice $four 5 four`. -/
def higherOrder : Code [] .nil [("four", unary), ("twice", .fn functions functions)] one :=
  thunk twice ▷ bind "twice" (by decide) ▷ thunk (num 2 ▷ op .mul) ▷
  call .here ▷ bind "four" (by decide) ▷ num 5 ▷ call .here

abbrev branch := Ty.fn .nil one
abbrev branches := Shape.cons .bool (.cons branch (.cons branch .nil))
abbrev forceTy := Ty.fn (.cons branch .nil) one
abbrev forceCtx : Ctx := [("force", forceTy)]

/-- `$x x`. Force is itself definable by binding and calling. -/
def force : Code [] (.cons branch .nil) [("x", branch)] one :=
  bind "x" (by decide) ▷ call .here

/-- `cswap $_ force`. -/
def choose : Code forceCtx branches (("_", branch) :: forceCtx) one :=
  op .cswap ▷ bind "_" (by decide) ▷ call (.there (by decide) .here)

/-- `($x x) $force (cswap $_ force) $if (11) (22) n 0 eq if`. -/
def conditional (n : Int64) : Code [] .nil (("if", .fn branches one) :: forceCtx) one :=
  thunk force ▷ bind "force" (by decide) ▷ thunk choose ▷ bind "if" (by decide) ▷
  thunk (num 11) ▷ thunk (num 22) ▷ num n ▷ num 0 ▷ op .eq ▷ call .here

/-- `'(quote) (3 -) cons car $dec 10 dec`. The quoted list is inert. -/
def pairOfCodeAndData : Code [] .nil [("dec", unary)] one :=
  quote (.pair (.atom "quote") .nil) ▷ thunk (num 3 ▷ op .sub) ▷ op .cons ▷ op .car ▷
  bind "dec" (by decide) ▷ num 10 ▷ call .here

/-- Extract the stack only after successful reference execution. -/
def observed {Δ : Ctx} {t : Shape} (p : Code [] .nil Δ t) : Option (List Forsp.Reference.Value) :=
  match Forsp.Reference.run 100 p.erase with
  | .done out => some out.stack
  | _ => none

end Silmaril.Calculi.ForspTyped.Examples
