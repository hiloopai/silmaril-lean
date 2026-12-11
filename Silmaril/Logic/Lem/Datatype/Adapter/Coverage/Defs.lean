module

public import Silmaril.Logic.Lem.Datatype.Adapter.Coverage.Read
public import Silmaril.Logic.Lem.Datatype.Adapter.Setup.Compare
public import Silmaril.Logic.Lem.Datatype.Adapter.Instance.Lookup

/-! # Shared tag and payload observations for recursive nominal types -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Adapter.Coverage
open Core
open Pattern (Bits Path Observations Cube)
variable {D : TypeModel}

structure Location (D : TypeModel) (c : TypeCtor) where
  schema : Schema
  valid : Interpretation schema.group D
  index : schema.header.Index
  head : valid.head index = c
  deriving DecidableEq

abbrev Reader (D : TypeModel) (c : TypeCtor) :=
  (ν : Sizes c.numArity) → (δ : TyEnv c.arity) → Codes δ → Code (D.interpret c ν δ)

/-- Non-datatype families may inspect their type arguments, but only
through the requested path depth. This keeps recursive readings finite. -/
structure BoundedReader (D : TypeModel) (c : TypeCtor) where
  read : Reader D c
  bounded : ∀ k ν δ xs ys, (∀ j, Same k (xs j) (ys j)) → Same k (read ν δ xs) (read ν δ ys)

/-- Datatype locations take priority. Fixed scalar codes require no
information from the type arguments. -/
structure Table (D : TypeModel) where
  lookup : (c : TypeCtor) → Option (Location D c)
  indexed : (c : TypeCtor) → Option (BoundedReader D c) := fun _ => none
  fixed : (c : TypeCtor) → (ν : Sizes c.numArity) → (δ : TyEnv c.arity) →
    (D.interpret c ν δ).carrier → Bits := fun _ _ _ _ => .zero

instance : CoeFun (Table D) (fun _ => (c : TypeCtor) → Option (Location D c)) := ⟨Table.lookup⟩
instance : Coe ((c : TypeCtor) → Option (Location D c)) (Table D) := ⟨fun f => {lookup := f}⟩

def table (P : Prepared) (hd : D = P.types) : Table D where
  lookup c := P.lookupGroup hd fun g =>
    (List.finRange g.header.names.length).findSome? fun i =>
      if e : g.law.head i = c then some ⟨⟨g.header, g.group⟩, g.law, i, e⟩ else none

def slotPath (j : Nat) : Path := true :: List.replicate j true ++ [false]

/-- Separate branches for the tag, the constructor payload and each field. -/
def slots (atSlot : Nat → Bits) (j : Nat) : Bits
  | [] => false
  | false :: path => atSlot j path
  | true :: path => slots atSlot (j+1) path

def code (tag : Nat) (atSlot : Nat → Bits) : Bits :=
  .node false (.nat tag) (slots atSlot 0)

/-- The last tag uses a lower bound. No phantom bit assignment can
require a constructor beyond the declared finite set. -/
def guard {n} (tag : Fin n) : Cube :=
  Cube.under [false] (if tag.val + 1 = n then Cube.successors tag.val else Cube.numeral tag.val)

variable {H : Header} {G : Group H} (h : Interpretation G D) (i : H.Index)

def contents (O : @Observations D) (ν : Sizes (h.head i).numArity) (δ : TyEnv (h.head i).arity) (κ : Codes δ)
    (c : G.Tag i) (x : Val δ (h.self i ν)) : Nat → Bits
  | 0 => read O δ κ (Payload.type (h.fields i ν c)) (Payload.encode δ _ (h.select i ν δ c x))
  | j+1 => if e : j < (G.layout i c).arity then
      read O δ κ (h.fields i ν c ⟨j,e⟩) (h.select i ν δ c x ⟨j,e⟩) else .zero

def member (O : @Observations D) : Reader D (h.head i) := fun ν δ κ x =>
  let c := h.tag i ν δ x
  code c.val (contents h i O ν δ κ c x)

@[instance_reducible] def step (T : Table D) (O : @Observations D) : @Observations D where
  named c := match T c with
    | none => match T.indexed c with
      | some r => r.read
      | none => fun ν δ _ => T.fixed c ν δ
    | some loc => loc.head ▸ member loc.valid loc.index O

@[instance_reducible] def iterations (T : Table D) : Nat → @Observations D
  | 0 => @Pattern.instObservations D
  | k+1 => step T (iterations T k)

/-- A nominal descent always consumes a path bit. Hence path length
bounds the iterations needed even for mutually recursive types. -/
@[instance_reducible] def observations (T : Table D) : @Observations D where
  named c ν δ κ x p := (iterations T (p.length+1)).named c ν δ κ x p

def Tracks (T : Table D) := T (h.head i) = some ⟨⟨H,G⟩,h,i,rfl⟩

end Silmaril.Logic.Lem.Datatype.Adapter.Coverage
