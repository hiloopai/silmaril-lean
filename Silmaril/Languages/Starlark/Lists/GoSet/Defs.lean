module

public import Silmaril.Languages.Starlark.Lists.GoDictionary.Deletion.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

open GoDictionary

/-- Detached ordered set storage for the pinned Go hash-table profile. This
is not a runtime `Value` or heap cell. Only row keys are observable; like
Go's `Set.Insert`, insertion supplies `None` as the table payload. -/
structure Storage where
  table : Deletion.Table

def empty : Storage := ⟨.empty⟩

def Storage.elements (storage : Storage) : List Value := storage.table.keys

def insert (heap : Heap) (storage : Storage) (element : Value) (seed : Option TextHash.Seed := none) :
    Except GoDictionary.Error Storage :=
  (Deletion.set heap storage.table element (.scalar .none) seed).map Storage.mk

/-- Reports whether an element was removed. The missing-element policy of
`remove` versus `discard` belongs to the eventual source API. -/
def erase (heap : Heap) (storage : Storage) (element : Value) (seed : Option TextHash.Seed := none) :
    Except GoDictionary.Error (Bool × Storage) :=
  (Deletion.delete heap storage.table element seed).map fun (old, table) => (old.isSome, ⟨table⟩)

/-- Use the reached heap for key comparisons without allocating or editing
any language cell. The caller receives successor storage separately. -/
def insertAt (storage : Storage) (element : Value) (seed : Option TextHash.Seed := none) :
    EStateM GoDictionary.Error State Storage := fun state =>
  match insert state.heap storage element seed with
  | .ok next => .ok next state
  | .error error => .error error state

def eraseAt (storage : Storage) (element : Value) (seed : Option TextHash.Seed := none) :
    EStateM GoDictionary.Error State (Bool × Storage) := fun state =>
  match erase state.heap storage element seed with
  | .ok next => .ok next state
  | .error error => .error error state

end Silmaril.Languages.Starlark.Lists.GoSet
