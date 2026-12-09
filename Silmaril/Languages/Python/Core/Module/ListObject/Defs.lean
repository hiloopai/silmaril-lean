module

public import Silmaril.Languages.Python.Core.Module.Defs

@[expose] public section

namespace Silmaril.Languages.Python.Core.Module

/-- A list identity with exact contents in its allocation heap. -/
structure ListObjectOf (element : Type) where
  address : Nat
  contents : List element
  deriving DecidableEq, Repr

abbrev ListObject := ListObjectOf Value

/-- Allocated lists remain available for observation in allocation order. -/
structure ListHeap where
  objects : Array (List Value)
  deriving DecidableEq, Repr

def ListHeap.empty : ListHeap := ⟨#[]⟩

def ListHeap.lookup (heap : ListHeap) (address : Nat) : Option (List Value) :=
  heap.objects[address]?

def ListHeap.allocate (heap : ListHeap) (contents : List Value) : ListObject × ListHeap :=
  (⟨heap.objects.size, contents⟩, ⟨heap.objects.push contents⟩)

end Silmaril.Languages.Python.Core.Module
