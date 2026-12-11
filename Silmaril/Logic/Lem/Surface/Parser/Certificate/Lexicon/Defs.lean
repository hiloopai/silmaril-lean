module

public import Silmaril.Logic.Lem.Surface.Lexer.Priority.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Certificate.Terminals

/-! # Priority among equal-length Lem operator matches -/

@[expose] public section
namespace Silmaril.Logic.Lem.Surface.Parser.Certificate.Lexicon

/-- Exact matches among runs starting with an operator other than dot or colon. -/
def fixed : List (String × String) :=
  [("@","At"), ("*","Star"), ("+","Plus"), (">=","GtEq"), ("=","Eq"), ("|","Bar"),
   ("->","Arrow"), ("&&","AmpAmp"), ("||","BarBar"), ("=>","EqGt"), ("==>","EqEqGt"),
   ("-->","MinusMinusGt"), ("<|","LtBar"), ("|>","BarGt"), ("<-","LeftArrow")]

/-- A choice of initial characters, a fixed continuation, and zero or
more operator characters (one or more if `plus`). -/
structure Family where
  initial : String
  next : List Char
  plus : Bool
  terminal : String
  deriving DecidableEq

/-- The overlapping variable-length alternatives in source order. -/
def families : List Family :=
  [⟨"!?~", [], false, "X"⟩,
   ⟨"*", ['*'], false, "StarstarX"⟩, ⟨"/%", [], false, "StarX"⟩, ⟨"*", [], true, "StarX"⟩,
   ⟨"+-", [], false, "PlusX"⟩, ⟨">", ['='], true, "GtEqX"⟩, ⟨"@^", [], false, "AtX"⟩,
   ⟨"=<>|&$", [], false, "EqualX"⟩]

/-- Applied to an already matched operator run. -/
def Family.accepts (f : Family) (c : Char) (xs : List Char) : Bool :=
  f.initial.contains c && decide (f.next <+: xs) && (!f.plus || xs != f.next)

/-- Among rules matching the *whole* run, the first one supplies the terminal. -/
def operator? (c : Char) (xs : List Char) : Option String :=
  (fixed.lookup (String.ofList (c :: xs))).orElse fun _ =>
    (families.find? (fun f => f.accepts c xs)).map Family.terminal

end Silmaril.Logic.Lem.Surface.Parser.Certificate.Lexicon
