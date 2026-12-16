module

public import Silmaril.Dwarf.Wire.Defs

/-! # Bounded byte grammars for terminated DWARF macro records -/

@[expose] public section
namespace Silmaril.Dwarf.Macros
open Wire

/-- Repetition through an explicit end record. Every nonterminal consumes
at least one byte. The terminal itself may consume bytes (opcode zero). -/
inductive Series {α : Type} (item : Cursor → Option α → Cursor → Prop) :
    Cursor → List α → Cursor → Prop where
  | done {c rest} : item c none rest → Series item c [] rest
  | more {c mid rest x xs} : item c (some x) mid → mid.remaining < c.remaining →
      Series item mid xs rest → Series item c (x :: xs) rest

/-- Tail-recursive repetition. Never return a successful truncated prefix. -/
def collect {α : Type} (item : Parser (Option α)) : Nat → List α → Parser (List α)
  | 0, _, _ => .error (.malformed "macro record limit")
  | k + 1, acc, c =>
    match item c with
    | .error err => .error err
    | .ok (none, rest) => .ok (acc.reverse, rest)
    | .ok (some x, mid) =>
      if mid.remaining < c.remaining then collect item k (x :: acc) mid
      else .error (.malformed "empty macro record")

/-- Closed grammar. All primitive interpretations describe bytes or positions. -/
inductive Rule : Type → Type 1 where
  | value {α} (v : α) : Rule α
  | reject {α} (reason : Issue) : Rule α
  | cursor : Rule Cursor
  | number (e : Endian) (width : Nat) : Rule Nat
  | unsigned : Rule Nat
  | signed : Rule Int
  | string : Rule (List UInt8)
  | slice (width : Nat) : Rule Cursor
  | sequence {α β} (first : Rule α) (next : α → Rule β) : Rule β
  | series {α} (item : Rule (Option α)) : Rule (List α)

namespace Rule
instance : Monad Rule where
  pure := value
  bind := sequence

/-- Language of the rule. It does not invoke a byte reader or use its fuel. -/
def Matches {α : Type} : Rule α → Cursor → α → Cursor → Prop
  | .value v, c, x, r => v = x ∧ c = r
  | .reject _, _, _, _ => False
  | .cursor, c, x, r => c = x ∧ c = r
  | .number e n, c, x, r => Field e n c x r
  | .unsigned, c, x, r => x < 2^64 ∧ ∃ ds, LebField 10 c ds r ∧ ds.unsigned = x
  | .signed, c, x, r => -(2^63) ≤ x ∧ x < 2^63 ∧ ∃ ds, LebField 10 c ds r ∧ ds.signed = x
  | .string, c, x, r => 0 ∉ x ∧ AtBytes c.data c.pos (x ++ [0]) ∧ Advanced c r (x.length + 1)
  | .slice n, c, x, r => Partition c x r n
  | .sequence g k, c, x, r => ∃ v mid, g.Matches c v mid ∧ (k v).Matches mid x r
  | .series g, c, xs, r => Series g.Matches c xs r

def read {α : Type} : Rule α → Parser α
  | .value v, c => .ok (v, c)
  | .reject err, _ => .error err
  | .cursor, c => .ok (c, c)
  | .number e n, c => field (uint e n) c
  | .unsigned, c => field uleb c
  | .signed, c => field sleb c
  | .string, c => field zbytes c
  | .slice n, c => field (take n) c
  | .sequence g k, c => do
    let (v, mid) ← g.read c
    (k v).read mid
  | .series g, c => collect g.read (c.remaining + 1) [] c

def byte : Rule Nat := number .little 1

def counted {α : Type} (g : Rule α) : Nat → Rule (List α)
  | 0 => pure []
  | n + 1 => do
    let x ← g
    return x :: (← counted g n)

end Rule
end Silmaril.Dwarf.Macros
