module

public import Silmaril.Logic.Lem.Core.Defs
public import Mathlib.Data.W.Basic

/-! # Simple parameterized inductive datatypes over pointed carriers -/

@[expose] public section

namespace Silmaril.Logic.Lem.Core.Datatype

/-- A constructor takes parameter fields followed by direct recursive children. -/
structure Constructor (params : Nat) where
  name : String
  fields : List (Fin params)
  children : Nat
  deriving Repr

structure Decl where
  modulePath : List String
  name : String
  params : Nat
  ctors : List (Constructor params)

namespace Decl

variable (D : Decl)

def head : TypeCtor := ⟨D.modulePath, D.name, D.params, 0⟩

def self {n : Nat} (args : Fin D.params → Ty n) : Ty n := .named D.head Fin.elim0 args

abbrev Index := Fin D.ctors.length
abbrev ctor (i : D.Index) := D.ctors.get i
abbrev Field (i : D.Index) := Fin (D.ctor i).fields.length
abbrev Child (i : D.Index) := Fin (D.ctor i).children

abbrev Payload (δ : TyEnv D.params) (i : D.Index) :=
  (j : D.Field i) → (δ ((D.ctor i).fields.get j)).carrier

/-- The polynomial has one label per constructor and payload, with one
branch per direct recursive field. -/
abbrev Tree (δ : TyEnv D.params) :=
  WType (fun l : Σ i : D.Index, D.Payload δ i => D.Child l.1)

def node {δ : TyEnv D.params} (i : D.Index) (p : D.Payload δ i)
    (xs : D.Child i → D.Tree δ) : D.Tree δ :=
  .mk ⟨i, p⟩ xs

abbrev Branches (δ : TyEnv D.params) (A B : Type) :=
  (i : D.Index) → D.Payload δ i → (D.Child i → A) → B

def cases {δ : TyEnv D.params} {B : Type} (b : D.Branches δ (D.Tree δ) B) : D.Tree δ → B
  | .mk ⟨i, p⟩ xs => b i p xs

def fold {δ : TyEnv D.params} {B : Type} (b : D.Branches δ B B) : D.Tree δ → B :=
  WType.elim B (fun ⟨⟨i, p⟩, xs⟩ => b i p xs)

/-- Parameters are pointed. A constructor without children can supply a point. -/
abbrev Base := {i : D.Index // (D.ctor i).children = 0}

def base? : Option D.Base :=
  let candidates := (List.finRange D.ctors.length).find? (fun i => (D.ctor i).children == 0)
  candidates.attach.map fun ⟨i, h⟩ =>
    ⟨i, by have e := List.find?_some h; exact eq_of_beq e⟩

/-- Local checks independent of the surrounding module namespace. -/
structure Checked where
  base : D.Base
  uniqueNames : (D.ctors.map Constructor.name).Nodup

def check? : Option D.Checked :=
  if h : (D.ctors.map Constructor.name).Nodup then
    D.base?.map fun i => ⟨i, h⟩
  else none

def point (i : D.Base) (δ : TyEnv D.params) : D.Tree δ :=
  D.node i.val (fun j => (δ ((D.ctor i.val).fields.get j)).point)
    (fun k => (Fin.cast i.property k).elim0)

def meaning (i : D.Base) : D.head.Meaning :=
  fun _ δ => ⟨D.Tree δ, D.point i δ⟩

@[instance_reducible] def install (i : D.Base) (I : TypeModel) : TypeModel :=
  I.bind D.head (D.meaning i)

/-- The generated operators may be used in any larger family table that
retains this carrier. The chosen point does not affect the operators. -/
def Realizes (I : TypeModel) : Prop :=
  ∀ δ, (I.interpret D.head Fin.elim0 δ).carrier = D.Tree δ

end Decl

end Silmaril.Logic.Lem.Core.Datatype
