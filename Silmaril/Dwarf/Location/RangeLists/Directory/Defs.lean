module

public import Silmaril.Dwarf.Location.RangeLists.Grammar.Defs
public import Silmaril.Dwarf.Location.ByteLists.Grammar.Defs

/-! # Validate list starts without treating intervening bytes as list records -/

@[expose] public section

namespace Silmaril.Dwarf.Location.RangeLists

open Wire (Cursor)

/-- CU association and contribution origin are supplied by the caller.
An optional independent inventory names section-relative starts in this
payload. When the offset array is nonempty the two sets must agree. -/
structure Input where
  ctx : Context
  format : Wire.Format
  src : Cursor
  initial : Option Nat := none
  starts : Option (List Nat) := none

def slotCount (t : Table) : Nat := t.offsets.remaining / t.format.offsetSize

def slotRef (t : Table) (i : Nat) : ListRef :=
  .indexed ⟨t.kind.sectionId .v5, t.offsets.pos⟩ i

/-- One bounded target with the exact offset digits at every index in order. -/
inductive Slots (t : Table) : Nat → Nat → List Nat → Prop
  | nil (i) : Slots t i 0 []
  | cons {i n pos ps} (lo : t.lists.pos ≤ pos) (hi : pos < t.lists.limit)
      (target : t.Targets (slotRef t i) pos) (tail : Slots t (i + 1) n ps) :
      Slots t i (n + 1) (pos :: ps)

def slots (t : Table) (i : Nat) : Nat → Except DecodeError (List Nat)
  | 0 => .ok []
  | n + 1 => do
    let c ← t.resolve (slotRef t i)
    return c.pos :: (← slots t (i + 1) n)

/-- Limit the quadratic comparison of starts and the depth of the slot scan. -/
def maxStarts : Nat := 1024

structure Directory where
  payload : Cursor
  target : Cursor
  starts : List Nat

/-- Without an array or inventory, only the payload origin is known.
A reference alone never creates a list start. -/
def Inventory (supplied : Option (List Nat)) (origin : Nat) (os ps : List Nat) : Prop :=
  match supplied with
  | none => ps = if os = [] then [origin] else os
  | some xs => ps = xs ∧ xs.length ≤ maxStarts ∧ (os = [] ∨ ∀ i, i ∈ os ↔ i ∈ xs)

def inventory (supplied : Option (List Nat)) (origin : Nat) (os : List Nat) :
    Except DecodeError (List Nat) :=
  match supplied with
  | none => .ok (if os = [] then [origin] else os)
  | some xs =>
    if xs.length ≤ maxStarts ∧ (os = [] ∨ (os ⊆ xs ∧ xs ⊆ os)) then .ok xs
    else .error .badTable

def Declared (s : Input) (kind : ListKind) (ref : ListRef) (d : Directory) : Prop :=
  match s.ctx.version with
  | .v4 => ∃ off, ref = .direct off ∧ off.sectionId = kind.sectionId .v4 ∧
      s.src.pos = 0 ∧ d.payload = s.src ∧ At s.src off.value d.target ∧
      Inventory s.starts s.src.pos [] d.starts
  | .v5 => ∃ t next os, Header s.ctx kind s.src t next ∧ t.format = s.format ∧
      d.payload = t.lists ∧ At t.lists d.target.pos d.target ∧ t.Targets ref d.target.pos ∧
      slotCount t ≤ maxStarts ∧ Slots t 0 (slotCount t) os ∧
      Inventory s.starts t.lists.pos os d.starts

def directory (s : Input) (kind : ListKind) (ref : ListRef) : Except DecodeError Directory :=
  match s.ctx.version with
  | .v4 =>
    match ref with
    | .indexed .. => .error .wrongVersion
    | .direct off =>
      if off.sectionId ≠ kind.sectionId .v4 then .error .wrongSection
      else if s.src.pos ≠ 0 then .error .badTable
      else do
        let c ← seek s.src off.value
        return ⟨s.src, c, ← inventory s.starts s.src.pos []⟩
  | .v5 => do
    let (t, _) ← readTable s.ctx kind s.src
    if t.format ≠ s.format then throw .badWidth
    if slotCount t > maxStarts then throw .tooLong
    let c ← t.resolve ref
    let os ← slots t 0 (slotCount t)
    return ⟨t.lists, c, ← inventory s.starts t.lists.pos os⟩

end Silmaril.Dwarf.Location.RangeLists
