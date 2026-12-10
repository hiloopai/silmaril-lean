module

public import Silmaril.Logic.Lem.Surface.Syntax.Defs

/-! # A decidable fragment of the variable-name regular expressions in Lem -/

@[expose] public section
namespace Silmaril.Logic.Lem.NameRestriction

/-- Identifier patterns matched at offset zero. -/
inductive Rule where
  | begins (text : List Char)
  | whole (text : List Char)
  | suffix (text : List Char)
  | indexed (text extra : List Char)
  | either (left right : Rule)
  deriving DecidableEq

def letter (c : Char) : Bool := c.isAlphanum || c == '_' || c == '\''
def classChar (c : Char) : Bool := letter c || c == ' '

/-- At offset zero an unanchored `v*` at the end may consume nothing. -/
def atom? (cs : List Char) : Option Rule :=
  let text := cs.takeWhile letter
  match cs.dropWhile letter with
  | [] | ['.', '*'] => some (.begins text)
  | ['$'] => some (.whole text)
  | ['*'] => if text.isEmpty then none else some (.begins text.dropLast)
  | '.' :: '+' :: tail =>
    if text = [] ∧ tail.dropWhile letter = ['$'] then some (.suffix (tail.takeWhile letter)) else none
  | '[' :: '0' :: '-' :: '9' :: tail =>
    if tail.dropWhile classChar = [']', '*', '$'] then some (.indexed text (tail.takeWhile classChar)) else none
  | _ => none

def alternatives? : List (List Char) → Option Rule
  | [] => none
  | [cs] => atom? cs
  | cs :: next :: more => do return .either (← atom? cs) (← alternatives? (next :: more))

/-- Lem's Surface string keeps both backslashes of the escaped Str alternation. -/
def alternatives (pattern : String) : List (List Char) :=
  (pattern.splitOn "\\\\|").map String.toList

def rule? (pattern : String) : Option Rule := alternatives? (alternatives pattern)

def Rule.Admits (name : String) : Rule → Prop
  | .begins xs => xs <+: name.toList
  | .whole xs => name.toList = xs
  | .suffix xs => xs.length < name.length ∧ xs <:+ name.toList
  | .indexed xs extra => xs <+: name.toList ∧ ∀ c ∈ name.toList.drop xs.length, c.isDigit ∨ c ∈ extra
  | .either a b => a.Admits name ∨ b.Admits name

def Rule.decideName (name : String) : (r : Rule) → Decidable (r.Admits name)
  | .begins _ | .whole _ | .suffix _ | .indexed .. => by unfold Rule.Admits; infer_instance
  | .either a b =>
    letI := a.decideName name
    letI := b.decideName name
    inferInstanceAs (Decidable (a.Admits name ∨ b.Admits name))

instance (r : Rule) (name : String) : Decidable (r.Admits name) := r.decideName name

inductive Atom : List Char → Rule → Prop where
  | plain {s} : (∀ c ∈ s, letter c) → Atom s (.begins s)
  | wildcard {s} : (∀ c ∈ s, letter c) → Atom (s ++ ['.', '*']) (.begins s)
  | whole {s} : (∀ c ∈ s, letter c) → Atom (s ++ ['$']) (.whole s)
  | suffix {s} : (∀ c ∈ s, letter c) → Atom ('.' :: '+' :: (s ++ ['$'])) (.suffix s)
  | indexed {s xs} : (∀ c ∈ s, letter c) → (∀ c ∈ xs, classChar c) →
      Atom (s ++ ('[' :: '0' :: '-' :: '9' :: (xs ++ [']', '*', '$']))) (.indexed s xs)
  | repeatLast {s} : (∀ c ∈ s, letter c) → s ≠ [] → Atom (s ++ ['*']) (.begins s.dropLast)

inductive Parses : List (List Char) → Rule → Prop where
  | one {a r} : Atom a r → Parses [a] r
  | more {a b bs r s} : Atom a r → Parses (b :: bs) s → Parses (a :: b :: bs) (.either r s)

end Silmaril.Logic.Lem.NameRestriction
