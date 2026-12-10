module

public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Generated.Defs
public import Silmaril.Logic.Lem.Datatype.Extension.Defs

/-! # Registering nominal carriers for the ordered constructors of a witness group -/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Source.Adapter

open Core Generation

local instance {d : Nat} {α : Type} [DecidableEq α] : DecidableEq (Fin d → α) :=
  fun _ _ => decidable_of_iff _ funext_iff.symm

deriving instance DecidableEq for Telescope, Constructor, Shape

structure Layout where
  members : Nat
  group : Shape 0 members
  index : Fin members
  deriving DecidableEq

abbrev Layout.value (l : Layout) := l.group.value .unit Fin.elim0 l.index

/-- A nominal carrier must be inhabited even if all the rules fail
their guards. The point need only be a tree, never a proof. -/
structure Registered where
  layout : Layout
  point : layout.value

abbrev Layouts := List (TypeCtor × Registered)
abbrev unitHead := nullary [] "unit"

/-- Allocate only witness heads. A larger compiler can retain its
standard result types and supply an isomorphism for each in Results. -/
@[instance_reducible] def Layouts.extend (ls : Layouts) (base : TypeModel) : TypeModel :=
  ⟨fun c sizes args => match ls.lookup c with
    | some r => ⟨r.layout.value, r.point⟩
    | none => base.interpret c sizes args⟩

def Layouts.heads (ls : Layouts) : List TypeCtor :=
  (ls.map Prod.fst).filter fun c => c != unitHead && c != maybeHead

@[instance_reducible] def Layouts.types (ls : Layouts) (base : TypeModel := .unit) : TypeModel :=
  ((ls.extend base).bind unitHead (fun _ _ => ⟨Unit, ()⟩)).bind maybeHead
    (fun _ args => ⟨Option (args (0 : Fin 1)).carrier, none⟩)

def Layouts.results (ls : Layouts) (base : TypeModel := .unit) : Results (ls.types base) where
  unit := Equiv.refl _
  maybe _ := Equiv.refl _

/-- Structural fields retain their values across type model extensions. -/
abbrev uniform (a : Ty 0) : Prop := Datatype.Supported [] a

instance (a : Ty 0) : Decidable (uniform a) :=
  Datatype.Template.decUses [] (Datatype.Template.closed a)

variable {m : Nat} (s : Shape 0 m)

def seeds : Nat → (i : Fin m) → Option (s.value .unit Fin.elim0 i)
  | 0 => fun _ => none
  | n+1 =>
    let prev := seeds n
    Datatype.Group.tabulate fun i => prev i <|> (List.finRange s.count).findSome? fun k =>
      let c := s.ctor k
      if h : c.head = i ∧ ∀ j, (prev (c.child j)).isSome then
        letI := TypeModel.unit
        let xs := fun j => ((c.locals.types j).denote Fin.elim0).point
        let v : s.value .unit Fin.elim0 c.head := .node k xs (fun j => (prev _).get (h.2 j))
        some (h.1 ▸ v)
      else none

def register (names : Fin m → Option TypeCtor) : Option Layouts := do
  let p := seeds s m
  let mut out := []
  for i in List.finRange m do
    if let some name := names i then
      let v ← p i
      out := (name, ⟨⟨m, s, i⟩, v⟩) :: out
  return out

end Silmaril.Logic.Lem.Indreln.Source.Adapter
