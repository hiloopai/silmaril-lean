module

public import Silmaril.Logic.Lem.Datatype.Template.Defs
public import Silmaril.Logic.Lem.Numeric.Source.Defs
public import Silmaril.Logic.Lem.Numeric.Thms

/-! # Type names, mixed profiles and formation after abbreviation expansion -/

@[expose] public section

namespace Silmaril.Logic.Lem.Datatype.Source
open Core
open Elaboration (Key components)

/-- The client supplies visible spellings and a ledger of canonical identities. -/
structure Env where
  visible : List (Key × Entry)
  heads : List TypeCtor
  declared : List Key := []
  ctors : List Key := []
  fields : List Key := []

def Env.initial : Env where
  visible := [(["nat"], ⟨⟨[], [], []⟩, .nat⟩), (["bool"], ⟨⟨[], [], []⟩, .bool⟩),
    (["list"], ⟨⟨[.ty], ["a"], []⟩, .list (.param 0)⟩)]
  heads := []

def Env.bind (E : Env) (path : Key) (name : String) (entry : Entry) : Env :=
  { E with
    visible := ([name], entry) :: (path ++ [name], entry) :: E.visible
    declared := (path ++ [name]) :: E.declared }

def Env.external (E : Env) (path : Key) (name : String) (p : Profile) : Env :=
  { (E.bind path name (p.nominal path name)) with heads := p.head path name :: E.heads }

/-- A right-associated product with at least two components. -/
def product {p : Profile} (a b : p.Ty) : List p.Ty → p.Ty
  | [] => .prod a b
  | c :: cs => .prod a (product b c cs)

/-- Source formation relative to the visible type table. No search or fuel occurs in the rules. -/
inductive Forms (E : Env) (p : Profile) : Surface.TypeNode → Arg p → Prop where
  | var (i : Fin p.types.length) : Forms E p (.var (p.types.get i)) (.ty (.param i))
  | length {x a} : Numeric.Source.LengthOf p.lengths x.val a → Forms E p (.length x) (.length a)
  | paren {x t} : Forms E p x.val t → Forms E p (.paren x) t
  | arrow {x y a b} : Forms E p x.val (.ty a) → Forms E p y.val (.ty b) →
      Forms E p (.arrow x y) (.ty (.arr a b))
  | tuple {x y a b} {xs : List Surface.Ty} {ts : Fin xs.length → p.Ty} :
      Forms E p x.val (.ty a) → Forms E p y.val (.ty b) →
      (∀ i, Forms E p (xs.get i).val (.ty (ts i))) →
      Forms E p (.tuple (x :: y :: xs)) (.ty (product a b (List.ofFn ts)))
  | app {path e} {xs : List Surface.Ty} {ts : Fin xs.length → Arg p} :
      E.visible.lookup (components path) = some e →
      (∀ i, Forms E p (xs.get i).val (ts i)) → (ok : Arg.Fits (List.ofFn ts) e.params) →
      Forms E p (.app path xs) (.ty (Arg.expand e _ ok))

end Silmaril.Logic.Lem.Datatype.Source
