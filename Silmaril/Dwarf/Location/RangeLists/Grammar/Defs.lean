module

public import Silmaril.Dwarf.Location.RangeLists.Header.Defs

/-! # DWARF 4 and 5 range-list byte grammar and CU address interpretation -/

@[expose] public section

namespace Silmaril.Dwarf.Location.RangeLists

open Wire (Cursor)
open ByteLists (fixedDigits lebDigits Digits)

/-- Resolve one unsigned index in this CU, retaining the exact wire field. -/
def indexedDigits (ctx : Context) (c : Cursor) (x : Nat) (r : Cursor) : Prop :=
  ∃ i, lebDigits c i r ∧ ctx.addr i = some x ∧ x < ctx.size.modulus

def Relative (base : Option Nat) (a b : Nat) (row : Entry) : Prop :=
  ∃ x, base = some x ∧ row = .bounded (x + a) (x + b)

/-- A zero pair terminates the list. An all-ones first address selects a
base. Other pairs require an applicable base. -/
def Legacy (size : Size) (base : Option Nat) (a b : Nat) (row : Entry) : Prop :=
  (a = 0 ∧ b = 0 ∧ row = .stop) ∨
  (a = size.modulus - 1 ∧ row = .base b) ∨
  ((a ≠ 0 ∨ b ≠ 0) ∧ a ≠ size.modulus - 1 ∧ Relative base a b row)

def PairFields (first second : Digits) (c r : Cursor) (values : Nat → Nat → Prop) : Prop :=
  ∃ a m b, first c a m ∧ second m b r ∧ values a b

/-- DWARF 5 RLE codes. In particular 5 selects a base, and 7 has a
variable-length second operand. There is no default-location tag. -/
def Operands (ctx : Context) (base : Option Nat) (c : Cursor) (row : Entry) (r : Cursor) :
    Nat → Prop
  | 0 => row = .stop ∧ r = c
  | 1 => ∃ x, indexedDigits ctx c x r ∧ row = .base x
  | 2 => PairFields (indexedDigits ctx) (indexedDigits ctx) c r fun x y => row = .bounded x y
  | 3 => PairFields (indexedDigits ctx) lebDigits c r fun x n => row = .bounded x (x + n)
  | 4 => PairFields lebDigits lebDigits c r fun a b => Relative base a b row
  | 5 => ∃ x, fixedDigits ctx.size.bytes c x r ∧ row = .base x
  | 6 => PairFields (fixedDigits ctx.size.bytes) (fixedDigits ctx.size.bytes) c r
      fun lo hi => row = .bounded lo hi
  | 7 => PairFields (fixedDigits ctx.size.bytes) lebDigits c r fun x n => row = .bounded x (x + n)
  | _ => False

def RecordBytes (ctx : Context) (base : Option Nat) (c : Cursor) (row : Entry) (r : Cursor) :
    Prop :=
  match ctx.version with
  | .v4 => PairFields (fixedDigits ctx.size.bytes) (fixedDigits ctx.size.bytes) c r
      fun a b => Legacy ctx.size base a b row
  | .v5 => ∃ tag m, fixedDigits 1 c tag m ∧ Operands ctx base m row r tag

/-- Mathematical, non-wrapping endpoints. Ignore equal endpoints,
preserve producer order, and change the base only on a base selection. -/
inductive Encoded (ctx : Context) : Option Nat → Cursor → List Span → Cursor → Prop
  | stop {b c r} (last : RecordBytes ctx b c .stop r) : Encoded ctx b c [] r
  | base {b c x mid xs r} (head : RecordBytes ctx b c (.base x) mid)
      (tail : Encoded ctx (some x) mid xs r) : Encoded ctx b c xs r
  | span {b c x y mid xs r} (head : RecordBytes ctx b c (.bounded x y) mid)
      (bounds : x ≤ y ∧ y < ctx.size.modulus) (tail : Encoded ctx b mid xs r) :
      Encoded ctx b c (if x < y then ⟨x, y⟩ :: xs else xs) r

end Silmaril.Dwarf.Location.RangeLists
