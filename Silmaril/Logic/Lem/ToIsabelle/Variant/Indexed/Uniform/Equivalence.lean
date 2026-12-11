module

public import Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Uniform.Source
public import Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Uniform.Layers

/-! # Exact indexed-to-regular maps and the two linked polymorphic Graft schemes -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Uniform
open Core Datatype.Indexed
set_option maxRecDepth 30000
attribute [local irreducible] before after src dst outer inner Example.g

/-- All assignments of the stand-alone Knot, including those not reached by Rise. -/
noncomputable def knotMap (q : Instance Source.K) (r : Instance Layers.K)
    (p : A (Source.arg q) ≃ A (Layers.arg r)) : Source.Knot q ≃ Layers.Knot r :=
  (Source.knots q).map (Layers.knots r) reset.listEquivOfEquiv p

variable (q : Instance Source.V) (r : Instance Layers.V)
  (p : A (Source.param q) ≃ A (Layers.param r))

/-- All widths, with the child at the assignment computed by the checked label. -/
noncomputable def vineMap : Source.Vine q ≃ Layers.Vine r :=
  Layer.graft (Source.branches q) (Source.steps q) (Layers.branches r) (Layers.steps r) reset p

theorem guard_eq (t : Source.Vine q) :
    Layer.guard (Layers.branches r) (Layers.steps r) (vineMap q r p t) =
    Layer.guard (Source.branches q) (Source.steps q) t :=
  Layer.graft_guard _ _ _ _ _ _ _

theorem match_eq (d : A (Source.param q)) (t : Source.Vine q) :
    Layer.fetch (Layers.branches r) (Layers.steps r) (p d) (vineMap q r p t) =
    p (Layer.fetch (Source.branches q) (Source.steps q) d t) :=
  Layer.graft_fetch _ _ _ _ _ _ _ _

/-- To keep the width visible at run time, pair the unindexed value with it. -/
noncomputable def tagged (t : Source.Vine q) : Nat × Layers.Vine r :=
  (Source.width q, vineMap q r p t)

theorem tagged_injective : Function.Injective (tagged q r p) :=
  fun _ _ eq => (vineMap q r p).injective (congrArg Prod.snd eq)

theorem tagged_image (y : Nat × Layers.Vine r) :
    y ∈ Set.range (tagged q r p) ↔ y.1 = Source.width q :=
  ⟨fun ⟨_, eq⟩ => congrArg Prod.fst eq.symm,
    fun e => ⟨(vineMap q r p).symm y.2, Prod.ext e.symm ((vineMap q r p).apply_symm_apply _)⟩⟩

theorem tagged_not_onto : ¬Function.Surjective (tagged q r p) := by
  intro onto
  let x := (@Ty.denote _ tw.types r.2 (Labels.self Layers.V r.1)).point
  exact Nat.succ_ne_self _ ((tagged_image q r p _).mp (onto (Source.width q + 1, x)))

/-- Every indexed root has a representation in the type of the linked
regular client. Use the root's actual pointed parameter unchanged. -/
noncomputable def realize : Source.Vine q ≃ dst.Tree (Source.param q) :=
  Layer.graft (Source.branches q) (Source.steps q)
    (Layers.top (Source.param q)) (Layers.next (Source.param q)) reset (.refl _)

theorem realize_grow (f x : A (Source.param q)) :
    realize q (Layer.grow (Source.branches q) (Source.steps q) f x) = dst.grow (Source.param q) f x := by
  rw [Layers.grow_eq]; exact Layer.graft_grow _ _ _ _ reset (.refl _) f x

theorem realize_fetch (d : A (Source.param q)) (t : Source.Vine q) :
    dst.fetch (Source.param q) d (realize q t) = Layer.fetch (Source.branches q) (Source.steps q) d t := by
  rw [Layers.fetch_eq]; exact Layer.graft_fetch _ _ _ _ reset (.refl _) d t

variable (δ θ : TyEnv 1) (e : A δ ≃ A θ)

/-- Use the assignments extracted from the actual fixed-width polymorphic signatures. -/
noncomputable def transport : src.Tree δ ≃ dst.Tree θ :=
  Layer.graft (Source.top δ) (Source.next δ) (Layers.top θ) (Layers.next θ) reset e

theorem grow_eq (f x : A δ) :
    transport δ θ e (src.grow δ f x) = dst.grow θ (e f) (e x) := by
  rw [transport, Source.grow_eq, Layers.grow_eq, Layer.graft_grow]

theorem fetch_eq (d : A δ) (t : src.Tree δ) :
    dst.fetch θ (e d) (transport δ θ e t) = e (src.fetch δ d t) := by
  rw [transport, Source.fetch_eq, Layers.fetch_eq, Layer.graft_fetch]

/-- Quantify over all trees of each target carrier, without an image premise. -/
theorem forall_fetch (P : (δ : TyEnv 1) → dst.Tree δ → A δ → Prop) :
    (∀ δ d t, P δ (transport δ δ (.refl _) t) (src.fetch δ d t)) ↔
    (∀ δ d t, P δ t (dst.fetch δ d t)) := by
  refine forall_congr' fun δ => forall_congr' fun d => ?_
  refine (forall_congr' fun t => ?_).trans (transport δ δ (.refl _)).forall_congr_right
  exact iff_of_eq (congrArg _ (fetch_eq δ δ (.refl _) d t).symm)

theorem fetch_grow (d f x : A δ) : src.fetch δ d (src.grow δ f x) = x := by
  rw [Source.fetch_eq, Source.grow_eq, Layer.grow, Layer.fetch_load]

theorem fetch_leaf (d x : A δ) : src.fetch δ d ((Source.top δ).pack (.inl x)) = d := by
  rw [Source.fetch_eq, Layer.fetch_leaf]

theorem fetch_back (d f : A δ) (xs : List Reset) :
    src.fetch δ d ((Source.top δ).pack (.inr (f, (Source.next δ).pack (.inl xs)))) = d := by
  rw [Source.fetch_eq, Layer.fetch_back]

theorem regular_grow (d f x : A δ) : dst.fetch δ d (dst.grow δ f x) = x := by
  have g := grow_eq δ δ (.refl _) f x
  have h := fetch_eq δ δ (.refl _) d (src.grow δ f x)
  rw [g, fetch_grow] at h; exact h

/-- Open Isabelle/HOL equations with three term variables and one arbitrary pointed type. -/
theorem equations :
    family.holds (Development.runtime sw) (comparison src.lhs (.var 2)) ∧
    family.holds (Development.runtime tw) (comparison dst.lhs (.var 2)) :=
  ⟨src.equation fetch_grow, dst.equation regular_grow⟩

end Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Uniform
