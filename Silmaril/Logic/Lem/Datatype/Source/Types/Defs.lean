module

public import Silmaril.Logic.Lem.Datatype.Template.Defs
public import Silmaril.Logic.Lem.Numeric.Source.Defs
public import Silmaril.Logic.Lem.Numeric.Thms
public import Silmaril.Logic.Lem.Elaboration.Shape.Annotation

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
  visible := [(["nat"], ⟨⟨[], [], []⟩, .nat, none⟩), (["bool"], ⟨⟨[], [], []⟩, .bool, none⟩),
    (["list"], ⟨⟨[.ty], ["a"], []⟩, .list (.param 0), none⟩)]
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

/-- Grouping in the declaration's *preceding* environment, with open
lengths. An application uses the key already frozen at the resolved
entry, never the spelling of that entry's original right-hand side. -/
inductive KeyOf (E : Env) (p : Profile) : Surface.TypeNode → p.Ty → Prop where
  | clear {x t} : Forms E p x (.ty t) → TupleShape.clear (t.erase Adapter.anchor) → KeyOf E p x t
  | paren {x t} : KeyOf E p x.val t → KeyOf E p (.paren x) t
  | arrow {x y a b} : KeyOf E p x.val a → KeyOf E p y.val b → KeyOf E p (.arrow x y) (.arr a b)
  | tuple {xs : List Surface.Ty} (ks : Fin xs.length → p.Ty) :
      2 ≤ xs.length → (∀ i, KeyOf E p (xs.get i).val (ks i)) →
      KeyOf E p (.tuple xs) (TupleShape.Symbolic.tuple (List.ofFn ks))
  | app {path e k} {xs : List Surface.Ty} (args : Fin xs.length → Arg p)
      (ok : Arg.Fits (List.ofFn args) e.params)
      (width : e.params.types.length = (Elaboration.Shape.slots xs).length)
      (ks : ∀ i : Fin e.params.types.length, TupleShape.Symbolic.Key
        (Template.arguments (Arg.types (List.ofFn args)) (i.cast ok.types.symm))) :
      E.visible.lookup (components path) = some e → e.HasKey k →
      (∀ i, Forms E p (xs.get i).val (args i)) →
      (∀ i, KeyOf E p ((Elaboration.Shape.slots xs).get (i.cast width)).val (ks i).val) →
      KeyOf E p (.app path xs) (Arg.expandKey e (List.ofFn args) ok k ks).val

/-- Both the stored and recoverable cases must refer to a key of
the original expression. The entry contains no lexical references. -/
def Frozen (E : Env) (p : Profile) (x : Surface.TypeNode) (t : p.Ty)
    (saved : Option (TupleShape.Symbolic.Key t)) : Prop :=
  ∃ k, (Entry.mk p t saved).HasKey k ∧ KeyOf E p x k.val

theorem Frozen.original {E p x t saved k} (h : Frozen E p x t saved)
    (use : (Entry.mk p t saved).HasKey k) : KeyOf E p x k.val := by
  obtain ⟨f, known, source⟩ := h
  exact known.unique use ▸ source

end Silmaril.Logic.Lem.Datatype.Source
