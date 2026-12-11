module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Uniform.Defs
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Both polymorphic operations at arbitrary pointed assignments -/

@[expose] public section
namespace Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Uniform

open Lem
open ToIsabelle.Variant.Indexed.Uniform (A Graft)
open scoped Lem.Shallow
set_option maxRecDepth 30000
attribute [local irreducible] src dst before after ToIsabelle.Variant.Indexed.Uniform.before ToIsabelle.Variant.Indexed.Uniform.after
attribute [local irreducible] ToIsabelle.Variant.Indexed.Uniform.src ToIsabelle.Variant.Indexed.Uniform.dst

variable (δ θ : Core.TyEnv 1) (p : A δ ≃ A θ)

theorem grow_eq (f x : A δ) :
    transport δ θ p (src.grow δ f x) = dst.grow θ (p f) (p x) := by
  lem_show ToIsabelle.Variant.Indexed.Uniform.transport δ θ p (ToIsabelle.Variant.Indexed.Uniform.src.grow δ f x) =
    ToIsabelle.Variant.Indexed.Uniform.dst.grow θ (p f) (p x)
  exact ToIsabelle.Variant.Indexed.Uniform.grow_eq δ θ p f x

theorem fetch_eq (d : A δ) (t : src.Tree δ) :
    dst.fetch θ (p d) (transport δ θ p t) = p (src.fetch δ d t) := by
  let u := cast (src_type δ) t
  lem_show ToIsabelle.Variant.Indexed.Uniform.dst.fetch θ (p d) (ToIsabelle.Variant.Indexed.Uniform.transport δ θ p u) =
    p (ToIsabelle.Variant.Indexed.Uniform.src.fetch δ d u)
  exact ToIsabelle.Variant.Indexed.Uniform.fetch_eq δ θ p d u

theorem fetch_grow (d f x : A δ) : src.fetch δ d (src.grow δ f x) = x := by
  lem_show ToIsabelle.Variant.Indexed.Uniform.src.fetch δ d (ToIsabelle.Variant.Indexed.Uniform.src.grow δ f x) = x
  exact ToIsabelle.Variant.Indexed.Uniform.fetch_grow δ d f x

theorem regular_grow (d f x : A δ) : dst.fetch δ d (dst.grow δ f x) = x := by
  have ok := fetch_eq δ δ (.refl _) d (src.grow δ f x)
  rw [grow_eq, fetch_grow] at ok
  exact ok

end Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Uniform
