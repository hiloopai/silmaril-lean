module

public import Silmaril.Dwarf.Location.ByteLists.Grammar.Defs

/-! # Checked location references and interpretation in the referencing CU -/

@[expose] public section

namespace Silmaril.Dwarf.Location.ByteLists

open Wire (Cursor)

/-- The caller supplies the legacy section or the header of the selected
v5 contribution. A legacy scan always starts at section offset zero. -/
def lookup (ctx : Context) (src : Cursor) (ref : ListRef) : Except DecodeError Located :=
  match ctx.version with
  | .v4 =>
    match ref with
    | .indexed .. => .error .wrongVersion
    | .direct off =>
      if off.sectionId ≠ .loc then .error .wrongSection
      else if src.pos ≠ 0 then .error .badTable
      else locate .v4 ctx.size off.value src.remaining src
  | .v5 => do
    let (t, _) ← readTable ctx .locations src
    let c ← t.resolve ref
    locate .v5 ctx.size c.pos t.lists.remaining t.lists

def Referenced (ctx : Context) (src : Cursor) (ref : ListRef) (l : Located) : Prop :=
  match ctx.version with
  | .v4 => ∃ off, ref = .direct off ∧ off.sectionId = .loc ∧ src.pos = 0 ∧
      l.Spec .v4 ctx.size src off.value
  | .v5 => ∃ t next, readTable ctx .locations src = .ok (t, next) ∧
      t.Targets ref l.start.pos ∧ l.Spec .v5 ctx.size t.lists l.start.pos

/-- A base may be a literal address or a CU address index. -/
def Address (ctx : Context) (indexed : Bool) (operand addr : Nat) : Prop :=
  addr < ctx.size.modulus ∧ if indexed then ctx.addr operand = some addr else operand = addr

def address (ctx : Context) (indexed : Bool) (operand : Nat) : Except DecodeError Nat :=
  match if indexed then ctx.addr operand else some operand with
  | none => .error (.noAddress operand)
  | some a => if a < ctx.size.modulus then .ok a else .error .badWidth

/-- Mathematical endpoints before the width and ordering checks. -/
def Endpoints (ctx : Context) (base : Option Nat) (form : Form) (a b : Nat) (r : Span) : Prop :=
  match form with
  | .offsets => ∃ x, base = some x ∧ r.lo = x + a ∧ r.hi = x + b
  | .indexes => Address ctx true a r.lo ∧ Address ctx true b r.hi
  | .indexLength => Address ctx true a r.lo ∧ r.hi = r.lo + b
  | .addresses => r.lo = a ∧ r.hi = b
  | .addressLength => r.lo = a ∧ r.hi = a + b

def interval (ctx : Context) (base : Option Nat) (form : Form) (a b : Nat) :
    Except DecodeError Span :=
  match form with
  | .offsets =>
    match base with
    | none => .error .missingBase
    | some x => checkedSpan ctx.size (x + a) (x + b)
  | .indexes => do checkedSpan ctx.size (← address ctx true a) (← address ctx true b)
  | .indexLength => do
    let x ← address ctx true a
    checkedSpan ctx.size x (x + b)
  | .addresses => checkedSpan ctx.size a b
  | .addressLength => checkedSpan ctx.size a (a + b)

/-- Resolve addresses before interpreting any expression. Keep empty
intervals here so the straight-line client still checks their payloads. -/
abbrev Blocks := List (Span × Cursor)

inductive Rows (ctx : Context) : Option Nat → List Change → Blocks → Prop
  | nil (base) : Rows ctx base [] []
  | base {base i a x xs bs} (addr : Address ctx i a x) (tail : Rows ctx (some x) xs bs) :
      Rows ctx base (.base i a :: xs) bs
  | bounded {base f a b block r xs bs} (range : Endpoints ctx base f a b r)
      (bounds : r.lo ≤ r.hi ∧ r.hi < ctx.size.modulus) (tail : Rows ctx base xs bs) :
      Rows ctx base (.bounded f a b block :: xs) ((r, block) :: bs)

def resolveRows (ctx : Context) (base : Option Nat) : List Change → Except DecodeError Blocks
  | [] => .ok []
  | .base i a :: xs => do resolveRows ctx (some (← address ctx i a)) xs
  | .bounded f a b block :: xs => do
    let r ← interval ctx base f a b
    return (r, block) :: (← resolveRows ctx base xs)

/-- Interpret just the referenced list with the released expression reader. -/
inductive Lowered (ctx : Context) : Blocks → List Binding → Prop
  | nil : Lowered ctx [] []
  | cons {r block d bs ds} (expr : readDescription ctx block = .ok d)
      (tail : Lowered ctx bs ds) :
      Lowered ctx ((r, block) :: bs) (if r.lo < r.hi then ⟨r, d⟩ :: ds else ds)

def lowerBlocks (ctx : Context) : Blocks → Except DecodeError (List Binding)
  | [] => .ok []
  | (r, block) :: bs => do
    let d ← readDescription ctx block
    let ds ← lowerBlocks ctx bs
    return if r.lo < r.hi then ⟨r, d⟩ :: ds else ds

def LocationsFrom (ctx : Context) (src : Cursor) (ref : ListRef) (base : Option Nat)
    (ls : Locations) : Prop :=
  ∃ l bs, Referenced ctx src ref l ∧ Rows ctx base l.list.rows bs ∧ Lowered ctx bs ls.entries ∧
    (match l.list.fallback with
    | none => ls.fallback = none
    | some block => ∃ d, readDescription ctx block = .ok d ∧ ls.fallback = some d)

/-- Strict alternative for packed lists. Feed the result to Plan or verifyAtPC. -/
def decode (ctx : Context) (src : Cursor) (ref : ListRef) (base : Option Nat) :
    Except DecodeError Locations := do
  let l ← lookup ctx src ref
  let bs ← resolveRows ctx base l.list.rows
  let entries ← lowerBlocks ctx bs
  match l.list.fallback with
  | none => return ⟨entries, none⟩
  | some block => return ⟨entries, some (← readDescription ctx block)⟩

end Silmaril.Dwarf.Location.ByteLists
