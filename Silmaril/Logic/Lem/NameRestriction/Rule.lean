module

public import Silmaril.Logic.Lem.Surface.Syntax.Defs

/-! # A decidable fragment of the variable-name regular expressions in Lem -/

@[expose] public section
namespace Silmaril.Logic.Lem.NameRestriction

def letter (c : Char) : Bool := c.isAlphanum || c == '_' || c == '\''
def classChar (c : Char) : Bool := letter c || c == ' '

abbrev Ranges := List (Char × Char)

inductive ClassItems : List Char → Ranges → Prop where
  | nil : ClassItems [] []
  | single {c tail is} : classChar c → ClassItems tail is → ClassItems (c :: tail) ((c,c) :: is)
  | interval {a b tail is} : classChar a → classChar b → a ≤ b → ClassItems tail is →
      ClassItems (a :: '-' :: b :: tail) ((a,b) :: is)

def items? : List Char → Option Ranges
  | [] => some []
  | a :: '-' :: b :: tail =>
    if classChar a ∧ classChar b ∧ a ≤ b then (items? tail).map ((a,b) :: ·) else none
  | a :: tail => if classChar a then (items? tail).map ((a,a) :: ·) else none

inductive Count where
  | once | optional | star | plus
  deriving DecidableEq

def Count.allows : Count → Nat → Bool
  | .once, n => n == 1
  | .optional, n => n ≤ 1
  | .star, _ => true
  | .plus, n => n != 0

def Count.mark : Count → List Char
  | .once => []
  | .optional => ['?']
  | .star => ['*']
  | .plus => ['+']

def classEnd (q : Count) (anchored : Bool) := ']' :: (q.mark ++ if anchored then ['$'] else [])

def end? : List Char → Option (Count × Bool)
  | [']'] => some (.once, false)
  | [']','$'] => some (.once, true)
  | [']','?'] => some (.optional, false)
  | [']','?','$'] => some (.optional, true)
  | [']','*'] => some (.star, false)
  | [']','*','$'] => some (.star, true)
  | [']','+'] => some (.plus, false)
  | [']','+','$'] => some (.plus, true)
  | _ => none

structure CharClass where
  negated : Bool
  ranges : Ranges
  count : Count
  anchored : Bool
  deriving DecidableEq

def CharClass.accepts (g : CharClass) (c : Char) : Bool :=
  g.ranges.any (fun (a, b) => a ≤ c && c ≤ b) != g.negated

def CharClass.matches (g : CharClass) (xs : List Char) : Bool :=
  if g.anchored then g.count.allows xs.length && xs.all g.accepts
  else g.count.allows 0 || xs.head?.any g.accepts

def classBody? (neg : Bool) (cs : List Char) : Option CharClass := do
  let is ← items? (cs.takeWhile (· != ']'))
  guard (!is.isEmpty)
  let (q, anchor) ← end? (cs.dropWhile (· != ']'))
  return ⟨neg,is,q,anchor⟩

def class? : List Char → Option CharClass
  | '^' :: tail => classBody? true tail
  | cs => classBody? false cs

inductive ClassSyntax : List Char → CharClass → Prop where
  | bracket {cs is} (neg : Bool) (q : Count) (anchor : Bool) :
    ClassItems cs is → is ≠ [] →
    ClassSyntax ((if neg then ['^'] else []) ++ cs ++ classEnd q anchor) ⟨neg,is,q,anchor⟩

/-- Identifier patterns matched at offset zero. -/
inductive Rule where
  | begins (text : List Char)
  | whole (text : List Char)
  | suffix (text : List Char)
  | bracket (text : List Char) (group : CharClass)
  | either (left right : Rule)
  deriving DecidableEq

def Rule.fromClass (text : List Char) (g : CharClass) : Rule :=
  if !g.anchored && g.count.allows 0 then .begins text else .bracket text g

/-- At offset zero an unanchored `v*` at the end may consume nothing. -/
def atom? (cs : List Char) : Option Rule :=
  let text := cs.takeWhile letter
  match cs.dropWhile letter with
  | [] | ['.', '*'] => some (.begins text)
  | ['$'] => some (.whole text)
  | ['*'] => if text.isEmpty then none else some (.begins text.dropLast)
  | '.' :: '+' :: tail =>
    if text = [] ∧ tail.dropWhile letter = ['$'] then some (.suffix (tail.takeWhile letter)) else none
  | '[' :: tail => (class? tail).map (Rule.fromClass text)
  | _ => none

def alternatives? : List (List Char) → Option Rule
  | [] => none
  | [cs] => atom? cs
  | cs :: next :: more => do return .either (← atom? cs) (← alternatives? (next :: more))

/-- Lem's Surface string keeps both backslashes of the escaped Str alternation. -/
def alternatives (pattern : String) : List (List Char) :=
  let cs := pattern.toList
  if cs.contains '|' then (pattern.splitOn "\\\\|").map String.toList else [cs]

def rule? (pattern : String) : Option Rule := alternatives? (alternatives pattern)

def Rule.Admits (name : String) : Rule → Prop
  | .begins xs => xs <+: name.toList
  | .whole xs => name.toList = xs
  | .suffix xs => xs.length < name.length ∧ xs <:+ name.toList
  | .bracket xs g => xs <+: name.toList ∧ g.matches (name.toList.drop xs.length)
  | .either a b => a.Admits name ∨ b.Admits name

def Rule.decideName (name : String) : (r : Rule) → Decidable (r.Admits name)
  | .begins _ | .whole _ | .suffix _ | .bracket .. => by unfold Rule.Admits; infer_instance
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
  | bracket {s cs g} : (∀ c ∈ s, letter c) → ClassSyntax cs g →
      Atom (s ++ ('[' :: cs)) (.fromClass s g)
  | repeatLast {s} : (∀ c ∈ s, letter c) → s ≠ [] → Atom (s ++ ['*']) (.begins s.dropLast)

inductive Parses : List (List Char) → Rule → Prop where
  | one {a r} : Atom a r → Parses [a] r
  | more {a b bs r s} : Atom a r → Parses (b :: bs) s → Parses (a :: b :: bs) (.either r s)

end Silmaril.Logic.Lem.NameRestriction
