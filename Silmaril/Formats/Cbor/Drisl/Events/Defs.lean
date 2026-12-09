module

public import Silmaril.Formats.Cbor.Drisl.Ast.Defs

/-! Counted events for ordered DRISL syntax. Structural validity preserves even
duplicate keys. Wire profiles and deterministic key order are separate checks. -/

@[expose] public section

namespace Silmaril.Formats.Cbor.Drisl.Events

abbrev Tree (N L : Type) := RawSyn String (Scalar N L)

/-- A link is one scalar, distinct from inline bytes. Counts are numbers of
children or key-value pairs, never byte lengths. -/
inductive Event (N L : Type) where
  | scalar (leaf : Scalar N L)
  | beginArray (count : Nat)
  | endArray
  | beginMap (count : Nat)
  | key (name : String)
  | endMap
  deriving DecidableEq

variable {N L : Type}

/-- Number of top-level values or members in a grammar production. -/
def arity : {i : JsonIx} → Tree N L i → Nat
  | .val, _ => 1
  | _, .nil | _, .objNil => 0
  | _, .cons _ xs | _, .objCons _ _ xs => arity xs + 1

/-- Flatten ordered syntax, without sorting, normalizing numbers or resolving links. -/
def emit : {i : JsonIx} → Tree N L i → List (Event N L)
  | _, .scalar leaf => [.scalar leaf]
  | _, .list xs => .beginArray (arity xs) :: emit xs ++ [.endArray]
  | _, .map xs => .beginMap (arity xs) :: emit xs ++ [.endMap]
  | _, .nil | _, .objNil => []
  | _, .cons v xs => emit v ++ emit xs
  | _, .objCons k v xs => .key k :: emit v ++ emit xs

/-- A value, a sequence of array elements or a sequence of map members. -/
inductive Grammar : JsonIx → Nat → List (Event N L) → Prop
  | scalar leaf : Grammar .val 1 [.scalar leaf]
  | array {n es} : Grammar .arr n es → Grammar .val 1 (.beginArray n :: es ++ [.endArray])
  | map {n es} : Grammar .obj n es → Grammar .val 1 (.beginMap n :: es ++ [.endMap])
  | nil : Grammar .arr 0 []
  | cons {n es fs} : Grammar .val 1 es → Grammar .arr n fs → Grammar .arr (n+1) (es ++ fs)
  | objNil : Grammar .obj 0 []
  | objCons k {n es fs} : Grammar .val 1 es → Grammar .obj n fs →
      Grammar .obj (n+1) (.key k :: es ++ fs)

/-- A right fold prepends children in source order. A map value waits for its key. -/
inductive Suffix (N L : Type) where
  | empty
  | root (v : Tree N L .val)
  | items (xs : Tree N L .arr) (outer : Suffix N L)
  | fields (xs : Tree N L .obj) (outer : Suffix N L)
  | pending (v : Tree N L .val) (xs : Tree N L .obj) (outer : Suffix N L)

def Suffix.prepend (v : Tree N L .val) : Suffix N L → Option (Suffix N L)
  | .empty => some (.root v)
  | .items xs outer => some (.items (.cons v xs) outer)
  | .fields xs outer => some (.pending v xs outer)
  | _ => none

def Suffix.step : Event N L → Suffix N L → Option (Suffix N L)
  | .scalar leaf, s => s.prepend (.scalar leaf)
  | .endArray, s => some (.items .nil s)
  | .endMap, s => some (.fields .objNil s)
  | .key k, .pending v xs s => some (.fields (.objCons k v xs) s)
  | .beginArray n, .items xs s => if n = arity xs then s.prepend (.list xs) else none
  | .beginMap n, .fields xs s => if n = arity xs then s.prepend (.map xs) else none
  | _, _ => none

/-- Reconstruct exactly one complete tree, rejecting malformed structure and counts. -/
def read? (es : List (Event N L)) : Option (Tree N L .val) :=
  match es.foldrM Suffix.step .empty with
  | some (.root v) => some v
  | _ => none

end Silmaril.Formats.Cbor.Drisl.Events
