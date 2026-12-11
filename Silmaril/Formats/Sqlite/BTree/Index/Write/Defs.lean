module

public import Silmaril.Formats.Sqlite.BTree.Rowid.Write.Defs

/-! A packed SQLite index tree from an already ordered sequence of records.
The writer never compares, synthesizes or duplicates keys. A boundary record
moves to the parent with its overflow reference intact. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.BTree.Index.Write

open Silmaril.Formats
open Rowid.Write (Error Page Plan layoutPage layoutOverflowChain be)

structure Entry where
  left? : Option Nat
  body : List UInt8

/-- Padding belongs to a leaf cell, never to its promoted record. -/
def Entry.bytes (e : Entry) : List UInt8 :=
  match e.left? with
  | none => e.body ++ List.replicate (4 - e.body.length) 0
  | some n => be 4 n ++ e.body

def frame (usable next : Nat) (payload : Bytes) (address : Nat → Nat := id) : Except Error (Entry × List Page) := do
  let localSize := Integrity.Overflow.localSize .index usable payload.length
  let bytes := payload.toList
  let head := (Varint.encode (UInt64.ofNat payload.length)).toList ++ bytes.take localSize
  if localSize == payload.length then return (⟨none, head⟩, [])
  let pages ← layoutOverflowChain usable next (bytes.drop localSize) address
  return (⟨none, head ++ be 4 (address next)⟩, pages)

def page (usable n : Nat) (right? : Option Nat) (entries : List Entry) : Except Error Page :=
  layoutPage usable n [] (if right?.isSome then 2 else 10) right? (entries.map Entry.bytes)

/-- On overflow promote the last record in the current run. Its old left
child becomes this run's right child. The incoming record starts the next
run, so the final non-root page always has at least one key. -/
def levels (usable root : Nat) (address : Nat → Nat) :
    Nat → Nat → Option Nat → List Entry → Except Error Plan
  | 0, _, _, _ => .error .tooManyLeaves
  | fuel + 1, start, right?, entries => do
      let header := if right?.isSome then 12 else 8
      let mut next := start
      let mut parents := []
      let mut pages := []
      let mut pending : List Entry := []
      let mut used := header
      for e in entries do
        let size := 2 + e.bytes.length
        if used + size > usable then
          let pivot :: rest := pending | throw (.pageFull (address next))
          if rest.isEmpty then throw (.pageFull (address next))
          let child ← page usable (address next) pivot.left? rest.reverse
          pages := child :: pages
          parents := { pivot with left? := some child.number } :: parents
          next := next + 1
          pending := []
          used := header
        pending := e :: pending
        used := used + size
      if parents.isEmpty then
        let top ← page usable root right? pending.reverse
        return ⟨root, next, [top]⟩
      let last ← page usable (address next) right? pending.reverse
      let plan ← levels usable root address fuel (next + 1) (some last.number) parents.reverse
      return { plan with pages := plan.pages ++ last :: pages }

/-- Reserve the root separately. Allocate overflow and then descendants
from the caller's free ordinal range. Root and childStart are ordinals.
As in the table writer, address must be injective and fix page one. -/
def encode (usable root : Nat) (records : List Bytes)
    (childStart : Nat := root + 1) (address : Nat → Nat := id) : Except Error Plan := do
  let mut next := max (root + 1) childStart
  let mut pages := []
  let mut entries := []
  for payload in records do
    let (entry, spill) ← frame usable next payload address
    entries := entry :: entries
    pages := spill ++ pages
    next := next + spill.length
  let plan ← levels usable (address root) address 20 next none entries.reverse
  return { plan with pages := plan.pages ++ pages }

end Silmaril.Formats.Sqlite.BTree.Index.Write
