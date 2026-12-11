module

public import Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Uniform.Thms
public import Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Uniform.Graft
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Read back the polymorphic client of the original indexed group -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Uniform
open Core Shallow Datatype.Indexed
open Variant.Ground.Example (plan checked)
open Example (vine knot namedParams sndTy element)
open Example.Vine (z)
set_option maxRecDepth 30000
attribute [local irreducible] before after Example.g checked outer inner src dst

namespace Source
abbrev V := S.heads vine
abbrev K := S.heads knot
abbrev Vine (q : Instance V) := Carrier sw.types V q
abbrev Knot (q : Instance K) := Carrier sw.types K q
abbrev leaf : S.group.Tag vine := ⟨0, by decide +kernel⟩
abbrev rise : S.group.Tag vine := ⟨1, by decide +kernel⟩
abbrev load : S.group.Tag knot := ⟨0, by decide +kernel⟩
abbrev back : S.group.Tag knot := ⟨1, by decide +kernel⟩

def child (q : Instance V) : Instance K :=
  (namedParams sw.types K q.2 (sndTy (S.labels.args vine q.1 rise (z (by lem_rfl))))).get (by lem_rfl)

def param (q : Instance V) : TyEnv 1 := cast (by lem_rfl) q.2
def arg (q : Instance K) : TyEnv 1 := cast (by lem_rfl) q.2

def width (q : Instance V) : Nat := q.1 (z (by lem_rfl))

theorem child_width (q : Instance V) :
    (child q).1 (z (by lem_rfl)) = width q + 1 := by lem_rfl

theorem child_type (q : Instance V) : arg (child q) 0 = pair (param q) 0 := by lem_rfl

noncomputable def branches (q : Instance V) :
    Layer (Vine q) (A (param q)) (A (param q) × Knot (child q)) :=
  layer (h := .indexed source.layout) (i := vine) (q := q)
    ⟨leaf, by lem_rfl, by lem_rfl⟩ ⟨rise, by lem_rfl, by lem_rfl⟩
    (by dsimp only; decide +kernel) (by dsimp only; decide +kernel)

def returns (q : Instance K) : Instance V :=
  (namedParams sw.types V q.2 (element (S.labels.args knot q.1 back (z (by lem_rfl))))).get (by lem_rfl)

def fixed : Instance V := cast (by lem_rfl) (plan.inst sw.types site)

private theorem ext_one {n} {X : Type _} (e : n = 1) (u v : Fin n → X) (eq : u (z e) = v (z e)) :
    u = v := by
  subst n; funext j; rw [Subsingleton.elim j (z rfl)]; exact eq

theorem returns_fixed (q : Instance K) : returns q = fixed := by
  apply Prod.ext <;> apply ext_one (by lem_rfl) <;> lem_rfl

theorem back_field (q : Instance K) :
    @Val _ sw.types q.2 (S.labels.args knot q.1 back (z (by lem_rfl))) = List Reset := by
  lem_show List (Vine (returns q)) = List Reset
  rw [returns_fixed]; lem_rfl

noncomputable def knots (q : Instance K) : Layer (Knot q) (List Reset) (A (arg q)) :=
  layer (h := .indexed source.layout) (i := knot) (q := q)
    ⟨back, by lem_rfl, back_field q⟩ ⟨load, by lem_rfl, by lem_rfl⟩
    (by dsimp only; decide +kernel) (by dsimp only; decide +kernel)

noncomputable def steps (q : Instance V) :
    Layer (Knot (child q)) (List Reset) (Bool × A (param q)) :=
  cast (by lem_rfl) (knots (child q))

/-! Instantiate the layers at the two checked scheme signatures. -/

def atType (δ : TyEnv 1) : Instance V :=
  (namedParams sw.types V δ src.tree).get (by lem_rfl)

theorem at_width (δ : TyEnv 1) : width (atType δ) = 2 := by lem_rfl

noncomputable def top (δ : TyEnv 1) :
    Layer (src.Tree δ) (A δ) (A δ × Knot (child (atType δ))) :=
  cast (by lem_rfl) (branches (atType δ))

noncomputable def next (δ : TyEnv 1) :
    Layer (Knot (child (atType δ))) (List Reset) (Bool × A δ) :=
  cast (by lem_rfl) (steps (atType δ))

theorem grow_eq (δ : TyEnv 1) (f x : A δ) :
    src.grow δ f x = Layer.grow (top δ) (next δ) f x := by lem_rfl

theorem fetch_eq (δ : TyEnv 1) (d : A δ) (t : src.Tree δ) :
    src.fetch δ d t = Layer.fetch (top δ) (next δ) d t := by lem_rfl

end Source
end Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Uniform
