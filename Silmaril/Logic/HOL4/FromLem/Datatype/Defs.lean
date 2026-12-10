module

public import Silmaril.Logic.HOL4.FromLem.Mapping.Thms
public import Silmaril.Logic.Lem.Datatype.Link.Defs
public import Silmaril.Logic.Lem.Datatype.Source.Check
public import Silmaril.Logic.Lem.Datatype.Induction.Thms

@[expose] public section

/-! # Named constructors for a linked Lem group

Fix the length arguments, retain polymorphism in the type parameters,
and expose just the constructor part of the generated language. Internal
payload operations, tests and selectors do not acquire imported names. -/

namespace Silmaril.Logic.HOL4.FromLem.Datatype

open Lem
open Lem.Datatype (Group Header Sizes)
open Mapping (Plan Route)

variable {H : Header} (G : Group H) (ν : Sizes H.lengths)

abbrev ctorScheme (i : H.Index) (c : G.Tag i) : Core.Scheme := ⟨H.params, G.ctorTy ν i c⟩

inductive Ctor : Core.Scheme → Type where
  | mk (i : H.Index) (c : G.Tag i) : Ctor (ctorScheme G ν i c)

def constructors : Core.Fragment := ⟨Ctor G ν⟩

def includeCtors : Core.Hom (constructors G ν) G.fragment
  | _, .mk i c => .op ν i c .ctor

variable {O : TypeOps} (p : Plan) (B : Library O) (S : Signature O)

structure Binding (i : H.Index) (c : G.Tag i) where
  route : Route
  listed : route ∈ p.val
  resolved : G.constructor? route.source = some ⟨i, c⟩
  covers : ∀ j, j ∈ (ty B (G.ctorTy ν i c)).vars
  declared : S.lookup route.target = some (scheme B (ctorScheme G ν i c) covers)

abbrev Bindings := (i : H.Index) → (c : G.Tag i) → Binding G ν p B S i c

def lookup (i : H.Index) (c : G.Tag i) : Option (Binding G ν p B S i c) :=
  p.val.attach.findSome? fun ⟨r, hr⟩ =>
    if id : G.constructor? r.source = some ⟨i, c⟩ then
      if covered : ∀ j, j ∈ (ty B (G.ctorTy ν i c)).vars then
        if decl : S.lookup r.target = some (scheme B (ctorScheme G ν i c) covered) then
          some ⟨r, hr, id, covered, decl⟩
        else none
      else none
    else none

/-- Require every constructor, even if absent from a particular term. -/
def bind : Lem.Elaboration.Check (Bindings G ν p B S) :=
  Lem.Datatype.Source.collect fun i => Lem.Datatype.Source.collect fun c =>
    match lookup G ν p B S i c with
    | none => Lem.Elaboration.reject default s!"missing or ill-typed HOL4 constructor {(H.head i).name} #{c.val}"
    | some x => .ok x

variable {G ν p B S}

def Bindings.link (b : Bindings G ν p B S) : Link B (constructors G ν) S where
  key | _, .mk i c => (b i c).route.target
  covers | _, .mk i c => (b i c).covers
  declared | _, .mk i c => (b i c).declared

variable {T : Core.TypeModel} (b : Bindings G ν p B S) (N : Model S)
  (std : Standard B N.families) (σ : Fin H.params → Ty O 0)

/-- Read the actual named primitive, transport its curried type and
apply its arguments in source order. -/
noncomputable def make (i : H.Index) (c : G.Tag i)
    (xs : Core.Curried.Args (params N.families σ) (G.args ν i c)) :
    Core.Val (params N.families σ) (H.self ν i) :=
  Core.Curried.uncurry _ _ _
    (cast (value_ty std σ (G.ctorTy ν i c)) (N.value (b i c).route.target _ (b i c).declared σ)) xs

/-- The structural recursion equations are stated on named constructors.
Recursive positions may occur inside products and lists. -/
def Equations {R : H.Index → Type} (algebra : G.Algebra (H.values T ν (params N.families σ)) R)
    (f : (i : H.Index) → Core.Val (params N.families σ) (H.self ν i) → R i) : Prop :=
  ∀ i c xs, f i (make b N std σ i c xs) =
    algebra i c (fun j => Lem.Datatype.Field.mapChildren ν _ f (G.field i c j) (xs j))

end Silmaril.Logic.HOL4.FromLem.Datatype
