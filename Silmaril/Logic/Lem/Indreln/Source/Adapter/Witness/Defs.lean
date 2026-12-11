module

public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Generated.Defs
public import Silmaril.Logic.Lem.Datatype.Extension.Defs

/-! # Registering nominal carriers for the ordered constructors of a witness group -/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Source.Adapter

open Core Generation

local instance {d : Nat} {α : Type} [DecidableEq α] : DecidableEq (Fin d → α) :=
  fun _ _ => decidable_of_iff _ funext_iff.symm

-- Transport only the finite dimensions. Extensional equality of the
-- computed fields need not reduce to reflexivity in the kernel.
instance {n} : DecidableEq (Telescope n)
  | ⟨a, xs⟩, ⟨b, ys⟩ =>
    if h : a = b then by subst b; exact decidable_of_iff (xs = ys) (by simp)
    else isFalse fun e => h (congrArg Telescope.arity e)

instance {n m} : DecidableEq (Constructor n m)
  | ⟨i, x, a, xs⟩, ⟨j, y, b, ys⟩ =>
    if h : a = b then by subst b; exact decidable_of_iff (i = j ∧ x = y ∧ xs = ys) (by simp)
    else isFalse fun e => h (congrArg Constructor.count e)

instance {n m} : DecidableEq (Shape n m)
  | ⟨a, xs⟩, ⟨b, ys⟩ =>
    if h : a = b then by subst b; exact decidable_of_iff (xs = ys) (by simp)
    else isFalse fun e => h (congrArg Shape.count e)

structure Layout where
  members : Nat
  group : Shape 0 members
  index : Fin members

instance : DecidableEq Layout
  | ⟨a, s, i⟩, ⟨b, t, j⟩ =>
    if h : a = b then by subst b; exact decidable_of_iff (s = t ∧ i = j) (by simp)
    else isFalse fun e => h (congrArg Layout.members e)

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

/-- Retain a seed's tree shape, filling its fields with points of the
actual preceding datatype carriers. A seed need not satisfy any guard. -/
def repoint (D : TypeModel) {m} {s : Shape 0 m} :
    {i : Fin m} → s.value .unit Fin.elim0 i → s.value D Fin.elim0 i
  | _, .node k _ sub =>
    .node k (fun j => (@Ty.denote 0 D Fin.elim0 ((s.ctor k).locals.types j)).point)
      (fun j => repoint D (sub j))

@[instance_reducible] def Layouts.over (ls : Layouts) (D : TypeModel) : TypeModel :=
  ⟨fun c sizes args => match ls.lookup c with
    | some r => ⟨r.layout.group.value D Fin.elim0 r.layout.index, repoint D r.point⟩
    | none => D.interpret c sizes args⟩

/-- Supported fields have the same interpretation inside the witness
carrier and in the final model used for the rule. -/
def Layouts.Realizes (ls : Layouts) (old : List TypeCtor) (D : TypeModel) : Prop :=
  ∀ path x {m} {s : Shape 0 m} {i : Fin m} {r : Registered},
    ls.lookup (nullary path x) = some r → r.layout = ⟨m, s, i⟩ → nullary path x ≠ unitHead →
    (∀ k j, Datatype.Supported old ((s.ctor k).locals.types j)) →
    ∀ δ, s.value D δ i = @Val 0 D δ (named path x)

/-- Structural fields retain their values across type model extensions. -/
abbrev uniform (a : Ty 0) : Prop := Datatype.Supported [] a

instance (a : Ty 0) : Decidable (uniform a) :=
  Datatype.Template.decUses [] (Datatype.Template.closed a)

variable {m : Nat} (s : Shape 0 m)

abbrev Seeds := (i : Fin m) → Option (s.value .unit Fin.elim0 i)

def seedLayer (prev : Seeds s) : Thunk (Seeds s) :=
  Datatype.Group.tabulate.build fun i => prev i <|> (List.finRange s.count).findSome? fun k =>
    let c := s.ctor k
    if h : c.head = i ∧ ∀ j, (prev (c.child j)).isSome then
      letI := TypeModel.unit
      let xs := fun j => ((c.locals.types j).denote Fin.elim0).point
      let v : s.value .unit Fin.elim0 c.head := .node k xs (fun j => (prev _).get (h.2 j))
      some (h.1 ▸ v)
    else none

def seedStep (prev : Seeds s) : Seeds s := (seedLayer s prev).get

/-- Materialize the entire preceding table once at each depth. Returning
a curried function directly can rebuild the table at each child lookup. -/
def seedTable : Nat → Thunk (Seeds s)
  | 0 => .pure fun _ => none
  | n+1 => seedLayer s (seedTable n).get

def seeds (n : Nat) : Seeds s := (seedTable s n).get

theorem seeds_succ (n : Nat) : seeds s (n+1) = seedStep s (seeds s n) := rfl

def register (names : Fin m → Option TypeCtor) : Option Layouts := do
  let p := seeds s m
  let mut out := []
  for i in List.finRange m do
    if let some name := names i then
      let v ← p i
      out := (name, ⟨⟨m, s, i⟩, v⟩) :: out
  return out

end Silmaril.Logic.Lem.Indreln.Source.Adapter
