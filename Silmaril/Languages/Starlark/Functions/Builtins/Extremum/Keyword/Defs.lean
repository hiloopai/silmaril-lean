module

public import Silmaril.Languages.Starlark.Lists.Core.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.ExtremumKeyword

open Lists (ExtremumKind)

/-- Unit-cost edit scripts, allowing at most `budget` edits. -/
inductive Within : Nat → List Char → List Char → Prop where
  | leftEmpty {budget right} : right.length ≤ budget → Within budget [] right
  | rightEmpty {budget left} : left.length ≤ budget → Within budget left []
  | keep {budget c left right} : Within budget left right → Within budget (c :: left) (c :: right)
  | replace {budget a b left right} : Within budget left right → Within (budget + 1) (a :: left) (b :: right)
  | delete {budget a b left right} : Within budget left (b :: right) → Within (budget + 1) (a :: left) (b :: right)
  | insert {budget a b left right} : Within budget (a :: left) right → Within (budget + 1) (a :: left) (b :: right)

/-- Decide bounded edit distance without building a table. The caller checks
length divergence first; for the fixed three-byte candidate at most two
edits can be relevant. -/
def within : Nat → List Char → List Char → Bool
  | budget, [], right => decide (right.length ≤ budget)
  | budget, left, [] => decide (left.length ≤ budget)
  | 0, a :: left, b :: right => a == b && within 0 left right
  | budget + 1, a :: left, b :: right =>
    (a == b && within (budget + 1) left right) || within budget left right ||
      within budget left (b :: right) || within budget (a :: left) right
termination_by budget left _ => (budget, left.length)

/-- Bound display and admit only names with a common ASCII spelling and
quoting convention. Keywords can arrive via `**` even without this shape. -/
def admits (name : String) : Bool :=
  name.utf8ByteSize ≤ 256 && match name.toList with
  | [] => false
  | c :: rest => (c.isAlpha || c == '_') && rest.all (fun c => c.isAlphanum || c == '_')

def fold (name : String) : List Char :=
  name.toList.filterMap fun c => if c == '_' then none else some c.toLower

/-- Go uses a strict bound `distance < (folded byte length + 1) / 2`.
For `key`, only folded lengths 3, 4 and 5 can meet this bound. -/
def suggestsKey (name : String) : Bool :=
  let letters := fold name
  if letters.length = 3 ∨ letters.length = 4 then within 1 letters ['k', 'e', 'y']
  else if letters.length = 5 then within 2 letters ['k', 'e', 'y']
  else false

def display (kind : ExtremumKind) (name : String) : Option (Array UInt8) :=
  if admits name then
    let suffix := if suggestsKey name then " (did you mean key?)" else ""
    some (s!"{kind.name}: unexpected keyword argument \"{name}\"{suffix}".toUTF8.data)
  else none

end Silmaril.Languages.Starlark.Functions.Builtins.ExtremumKeyword
