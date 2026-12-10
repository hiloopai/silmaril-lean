module

public import Silmaril.Logic.Lem.Surface.Syntax.Defs

/-! # A decidable fragment of the variable-name regular expressions in Lem -/

@[expose] public section
namespace Silmaril.Logic.Lem.NameRestriction

/-- Identifier patterns with an optional end anchor. -/
inductive Rule where
  | begins (text : List Char)
  | whole (text : List Char)
  | indexed (text : List Char)
  deriving DecidableEq

def letter (c : Char) : Bool := c.isAlphanum || c == '_' || c == '\''

/-- At offset zero an unanchored `v*` at the end may consume nothing. -/
def rule? (pattern : String) : Option Rule :=
  let cs := pattern.toList
  let text := cs.takeWhile letter
  match cs.dropWhile letter with
  | [] | ['.', '*'] => some (.begins text)
  | ['$'] => some (.whole text)
  | ['[', '0', '-', '9', ']', '*', '$'] => some (.indexed text)
  | ['*'] => if text.isEmpty then none else some (.begins text.dropLast)
  | _ => none

def Rule.Admits (r : Rule) (name : String) : Prop :=
  match r with
  | .begins xs => xs <+: name.toList
  | .whole xs => name.toList = xs
  | .indexed xs => xs <+: name.toList ∧ ∀ c ∈ name.toList.drop xs.length, c.isDigit

instance (r : Rule) (name : String) : Decidable (r.Admits name) := by
  unfold Rule.Admits; split <;> infer_instance

/-- Concrete grammar for the supported expressions. -/
inductive Parses : List Char → Rule → Prop where
  | plain {s} : (∀ c ∈ s, letter c) → Parses s (.begins s)
  | wildcard {s} : (∀ c ∈ s, letter c) → Parses (s ++ ['.', '*']) (.begins s)
  | whole {s} : (∀ c ∈ s, letter c) → Parses (s ++ ['$']) (.whole s)
  | indexed {s} : (∀ c ∈ s, letter c) → Parses (s ++ "[0-9]*$".toList) (.indexed s)
  | repeatLast {s} : (∀ c ∈ s, letter c) → s ≠ [] → Parses (s ++ ['*']) (.begins s.dropLast)

end Silmaril.Logic.Lem.NameRestriction
