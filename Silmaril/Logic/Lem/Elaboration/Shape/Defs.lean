module

public import Silmaril.Logic.Lem.TupleShape.Thms

/-! # Source keys for rank-one schemes and monomorphic locals

These types check the representation. A producer must also justify a
non-unique grouping against the source in the declaring scope.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration.Shape
open Core (Ctx Ty)
variable {n d : Nat}

/-- For an overloaded value this is the plain scheme, before dictionary passing. -/
abbrev Scheme (s : Core.Scheme) := TupleShape.Key s.body

structure Binding where
  scheme : Core.Scheme
  key : Scheme scheme
  deriving DecidableEq

/-- Check the arity before comparing bodies. Keep casts by function
extensionality on nominal arguments out of the returned key's data. -/
def Binding.at? : Binding → (s : Core.Scheme) → Option (Scheme s)
  | ⟨⟨n, a⟩, x⟩, ⟨m, b⟩ =>
    if h : n = m then by
      subst m
      exact if e : a = b then some ⟨x.val, x.property.1, x.property.2.trans e⟩ else none
    else none

def recover (a : Ty n) : Option (TupleShape.Key a) :=
  if h : TupleShape.clear a then some (TupleShape.ofClear a h) else none

abbrev Locals (Γ : Ctx n d) := (i : Fin d) → Option (TupleShape.Key (Γ i))

namespace Locals
variable {Γ : Ctx n d}

def empty (Γ : Ctx n d) : Locals Γ := fun _ => none

/-- A new binder without evidence still shadows the preceding binder. -/
def push (δ : Locals Γ) (a : Ty n) (x : Option (TupleShape.Key a)) : Locals (Γ.push a) :=
  Fin.cases x δ

def get (δ : Locals Γ) (i : Fin d) : Option (TupleShape.Key (Γ i)) :=
  δ i <|> recover (Γ i)

end Locals
end Silmaril.Logic.Lem.Elaboration.Shape
