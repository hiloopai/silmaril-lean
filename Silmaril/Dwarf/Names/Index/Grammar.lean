module

public import Silmaril.Dwarf.Wire.Defs

/-! # Bounded field grammar for DWARF lookup tables -/

@[expose] public section
namespace Silmaril.Dwarf.Names.Index
open Wire

/-- One description of field order. The two interpretations below use
independent byte relations and executable readers respectively. -/
inductive Rule : Type → Type 1 where
  | ret {α} (v : α) : Rule α
  | fail {α} (err : Issue) : Rule α
  | seq {α β} (r : Rule α) (k : α → Rule β) : Rule β
  | here : Rule Cursor
  | fixed (e : Endian) (width : Nat) : Rule Nat
  | unsigned : Rule Nat
  | signed : Rule Int
  | cstring : Rule (List UInt8)
  | slice (n : Nat) : Rule Cursor
  | length (e : Endian) : Rule (Format × Nat)
  | within {α} (c : Cursor) (r : Rule α) : Rule (α × Cursor)
  | series {α} (r : Rule (Option α)) : Rule (List α)

instance : Monad Rule where
  pure := .ret
  bind := .seq

/-- A series ends at a decoded terminator. Each preceding item
consumes bytes. The relation has no iteration limit. -/
inductive Series {α : Type} (r : Cursor → Option α → Cursor → Prop) :
    Cursor → List α → Cursor → Prop where
  | stop {c d} : r c none d → Series r c [] d
  | next {c d z x xs} : r c (some x) d → d.remaining < c.remaining →
      Series r d xs z → Series r c (x :: xs) z

/-- Field leaves constrain original radix digits, LEB spellings, bounded
splits and NUL termination. No leaf invokes a byte reader. -/
def Rule.encodes {α : Type} : Rule α → Cursor → α → Cursor → Prop
  | .ret v, c, x, d => x = v ∧ d = c
  | .fail _, _, _, _ => False
  | .seq r k, c, x, d => ∃ y mid, r.encodes c y mid ∧ (k y).encodes mid x d
  | .here, c, x, d => x = c ∧ d = c
  | .fixed e w, c, x, d => Field e w c x d
  | .unsigned, c, x, d => x < 2 ^ 64 ∧ ∃ ds, LebField 10 c ds d ∧ ds.unsigned = x
  | .signed, c, x, d => -(2 ^ 63) ≤ x ∧ x < 2 ^ 63 ∧ ∃ ds, LebField 10 c ds d ∧ ds.signed = x
  | .cstring, c, x, d => 0 ∉ x ∧ AtBytes c.data c.pos (x ++ [0]) ∧ Advanced c d (x.length + 1)
  | .slice n, c, x, d => Partition c x d n
  | .length e, c, x, d => LengthFields e x.1 c x.2 d
  | .within s r, c, x, d => r.encodes s x.1 x.2 ∧ d = c
  | .series r, c, xs, d => Series r.encodes c xs d

def readSeries {α : Type} (p : Parser (Option α)) (c : Cursor) (acc : List α) :
    Nat → Except Issue (List α × Cursor)
  | 0 => .error (.malformed "missing terminator")
  | k + 1 =>
    match p.run c with
    | .error err => .error err
    | .ok (none, d) => .ok (acc.reverse, d)
    | .ok (some x, d) =>
      if d.remaining < c.remaining then readSeries p d (x :: acc) k
      else .error (.malformed "entry made no progress")

def Rule.parser {α : Type} : Rule α → Parser α
  | .ret v => fun c => .ok (v, c)
  | .fail err => fun _ => .error err
  | .seq r k => fun c =>
    match r.parser.run c with
    | .error err => .error err
    | .ok (v, d) => (k v).parser.run d
  | .here => fun c => .ok (c, c)
  | .fixed e w => field (uint e w)
  | .unsigned => field uleb
  | .signed => field sleb
  | .cstring => field zbytes
  | .slice n => field (take n)
  | .length e => field (initialLength e)
  | .within s r => fun c => (r.parser.run s).map (fun p => (p, c))
  | .series r => fun c => readSeries r.parser c [] (c.remaining + 1)

/-- Read only the selected contribution. Require exact exhaustion of its body. -/
def framed {α : Type} (e : Endian) (r : Format → Rule α) : Rule α := do
  let (f, n) ← .length e
  let body ← .slice n
  let (x, rest) ← .within body (r f)
  if rest.pos = rest.limit then pure x else .fail (.malformed "trailing bytes")

end Silmaril.Dwarf.Names.Index
end
