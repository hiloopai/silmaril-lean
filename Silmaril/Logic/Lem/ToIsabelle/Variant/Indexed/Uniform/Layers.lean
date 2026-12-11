module

public import Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Uniform.Thms
public import Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Uniform.Graft
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Read back the polymorphic client of the two regular layers -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Uniform
open Core Shallow Datatype.Indexed
open Variant.Ground.Example (plan checked)
open Example (namedParams sndTy element)
open Example.Vine (z)
set_option maxRecDepth 30000
attribute [local irreducible] before after Example.g checked outer inner src dst

namespace Layers
abbrev v : outer.header.Index := ⟨0, by decide +kernel⟩
abbrev k : inner.header.Index := ⟨0, by decide +kernel⟩
abbrev V := outer.header.head v
abbrev K := inner.header.head k
abbrev Vine (q : Instance V) := Carrier tw.types V q
abbrev Knot (q : Instance K) := Carrier tw.types K q
abbrev leaf : outer.group.Tag v := ⟨0, by decide +kernel⟩
abbrev rise : outer.group.Tag v := ⟨1, by decide +kernel⟩
abbrev load : inner.group.Tag k := ⟨0, by decide +kernel⟩
abbrev back : inner.group.Tag k := ⟨1, by decide +kernel⟩

def child (q : Instance V) : Instance K :=
  (namedParams tw.types K q.2 (sndTy (outer.group.args q.1 v rise (z (by lem_rfl))))).get (by lem_rfl)

def param (q : Instance V) : TyEnv 1 := cast (by lem_rfl) q.2
def arg (q : Instance K) : TyEnv 1 := cast (by lem_rfl) q.2

noncomputable def branches (q : Instance V) :
    Layer (Vine q) (A (param q)) (A (param q) × Knot (child q)) :=
  layer (h := .regular outerExports.layout) (i := v) (q := q)
    ⟨leaf, by lem_rfl, by lem_rfl⟩ ⟨rise, by lem_rfl, by lem_rfl⟩
    (by dsimp only; decide +kernel) (by dsimp only; decide +kernel)

abbrev G := plan.header.head site

def returns (q : Instance K) : Instance G :=
  (namedParams tw.types G q.2 (element (inner.group.args q.1 k back (z (by lem_rfl))))).get (by lem_rfl)

theorem back_field (q : Instance K) :
    @Val _ tw.types q.2 (inner.group.args q.1 k back (z (by lem_rfl))) = List Regular := by
  lem_show List (Carrier tw.types G (returns q)) = List Regular
  exact congrArg (fun vs => List (Carrier tw.types G vs)) (Subsingleton.elim _ (Datatype.Adapter.anchor, Fin.elim0))

noncomputable def knots (q : Instance K) : Layer (Knot q) (List Regular) (A (arg q)) :=
  layer (h := .regular innerExports.layout) (i := k) (q := q)
    ⟨back, by lem_rfl, back_field q⟩ ⟨load, by lem_rfl, by lem_rfl⟩
    (by dsimp only; decide +kernel) (by dsimp only; decide +kernel)

noncomputable def steps (q : Instance V) :
    Layer (Knot (child q)) (List Regular) (Bool × A (param q)) :=
  cast (by lem_rfl) (knots (child q))

/-! Instantiate the layers at the two checked scheme signatures. -/

def atType (δ : TyEnv 1) : Instance V :=
  (namedParams tw.types V δ dst.tree).get (by lem_rfl)

noncomputable def top (δ : TyEnv 1) :
    Layer (dst.Tree δ) (A δ) (A δ × Knot (child (atType δ))) :=
  cast (by lem_rfl) (branches (atType δ))

noncomputable def next (δ : TyEnv 1) :
    Layer (Knot (child (atType δ))) (List Regular) (Bool × A δ) :=
  cast (by lem_rfl) (steps (atType δ))

theorem grow_eq (δ : TyEnv 1) (f x : A δ) :
    dst.grow δ f x = Layer.grow (top δ) (next δ) f x := by lem_rfl

theorem fetch_eq (δ : TyEnv 1) (d : A δ) (t : dst.Tree δ) :
    dst.fetch δ d t = Layer.fetch (top δ) (next δ) d t := by lem_rfl

end Layers
end Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Uniform
