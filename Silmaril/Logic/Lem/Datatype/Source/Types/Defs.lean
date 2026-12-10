module

public import Silmaril.Logic.Lem.Datatype.Template.Defs
public import Silmaril.Logic.Lem.Elaboration.Signature.Defs

/-! # Type names, mixed profiles and formation after abbreviation expansion -/

@[expose] public section

namespace Silmaril.Logic.Lem.Datatype.Source
open Core
open Elaboration (Key components Check reject)

inductive Kind where
  | ty | length
  deriving DecidableEq, Repr

structure Profile where
  order : List Kind
  types : List String
  lengths : List String

def profile : List Surface.Param → Profile
  | [] => ⟨[], [], []⟩
  | .ty x :: ps =>
    let p := profile ps
    ⟨.ty :: p.order, x.val :: p.types, p.lengths⟩
  | .length x :: ps =>
    let p := profile ps
    ⟨.length :: p.order, p.types, x.val :: p.lengths⟩

abbrev Profile.Ty (p : Profile) := Template p.types.length p.lengths.length
abbrev Profile.Num (p : Profile) := NumExpr p.lengths.length

structure Entry where
  params : Profile
  body : params.Ty

def Profile.head (p : Profile) (path : Key) (name : String) : TypeCtor :=
  ⟨path, name, p.types.length, p.lengths.length⟩

def Profile.nominal (p : Profile) (path : Key) (name : String) : Entry :=
  ⟨p, .named (p.head path name) NumExpr.var Template.param⟩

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

inductive Arg (p : Profile) where
  | ty (t : p.Ty)
  | length (a : p.Num)

namespace Arg
variable {p : Profile}

def kind : Arg p → Kind
  | .ty _ => .ty
  | .length _ => .length

def types (xs : List (Arg p)) : List p.Ty :=
  xs.filterMap fun a => match a with | .ty t => some t | _ => none

def lengths (xs : List (Arg p)) : List p.Num :=
  xs.filterMap fun a => match a with | .length n => some n | _ => none

structure Fits (xs : List (Arg p)) (q : Profile) : Prop where
  order : xs.map kind = q.order
  types : (types xs).length = q.types.length
  lengths : (lengths xs).length = q.lengths.length

def expand (e : Entry) (xs : List (Arg p)) (ok : Fits xs e.params) : p.Ty :=
  e.body.subst (fun i => (types xs).get (i.cast ok.types.symm))
    (fun i => (lengths xs).get (i.cast ok.lengths.symm))

end Arg

/-- A right-associated product with at least two components. -/
def product {p : Profile} (a b : p.Ty) : List p.Ty → p.Ty
  | [] => .prod a b
  | c :: cs => .prod a (product b c cs)

inductive LengthOf (p : Profile) : Surface.LengthNode → p.Num → Prop where
  | var (i : Fin p.lengths.length) : LengthOf p (.var (p.lengths.get i)) (.var i)
  | const (n) : LengthOf p (.const n) (.lit n)
  | paren {x a} : LengthOf p x.val a → LengthOf p (.paren x) a
  | plus {x y a b} : LengthOf p x.val a → LengthOf p y.val b → LengthOf p (.plus x y) (.add a b)
  | times {x y a b} : LengthOf p x.val a → LengthOf p y.val b → LengthOf p (.times x y) (.mul a b)

/-- Source formation relative to the visible type table. No search or fuel occurs in the rules. -/
inductive Forms (E : Env) (p : Profile) : Surface.TypeNode → Arg p → Prop where
  | var (i : Fin p.types.length) : Forms E p (.var (p.types.get i)) (.ty (.param i))
  | length {x a} : LengthOf p x.val a → Forms E p (.length x) (.length a)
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
