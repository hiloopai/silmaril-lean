module

public import Silmaril.Semantics.ITree.Signature.Thms
import Silmaril.Proofs.Semantics.ITree.Signature.Map

/-! # Translating weak trees with a result map, across universes

`Hom.tree f a` translates a weak interaction tree along a signature morphism
`f` and a result map `a : A → B`, where `A` and `B` may live in different
universes. `Hom.tree_bind` and `Hom.tree_iter` previously covered only
`a = id`. Here sequencing and complete iteration commute with an arbitrary
result map:

- `Hom.tree_bind_map`: `f.tree b (t >>= k) = f.tree a t >>= k'` whenever
  `k' (a z) = f.tree b (k z)`.
- `Hom.tree_iter_map`: `f.tree b (iter step x) = iter step' (a x)` whenever
  `step' (a z) = f.tree (Sum.map b a) (step z)`. This is uniformity across
  universes.
- `Hom.tree_diverge_map`: silent divergence is preserved.
- `part_iter_map`: the underlying cross-universe law for partial iteration.
  It follows from the finite-run characterization of `Part` iteration.

With `f = 𝟙` and `a = ULift.up`, these laws lift a computation to a higher
result universe. `Hom.tree_comp` with `ULift.down` then recovers it, so
equalities can be tested on the original universe.
-/

public section

namespace Silmaril.Elgot.ITree.Signature

universe u v w

variable {S T : Signature.{u}}

/-- Partial iteration commutes with a state and result map, across universes. -/
theorem part_iter_map {X C : Type v} {Y D : Type w} (state : X → Y) (result : C → D)
    (f : X → _root_.Part (C ⊕ X)) (g : Y → _root_.Part (D ⊕ Y))
    (step : ∀ x, _root_.Part.map (Sum.map result state) (f x) = g (state x)) (x : X) :
    _root_.Part.map result (Elgot.iter f x) = Elgot.iter g (state x) :=
  Proofs.part_iter_map state result f g step x

theorem Hom.tree_diverge_map {A : Type v} {B : Type w} (f : S ⟶ T) (a : A → B) :
    f.tree a (diverge : Tree S.Event A) = diverge :=
  Proofs.tree_diverge_map f a

/-- Sequencing commutes with a result map, across universes. -/
theorem Hom.tree_bind_map {A B : Type v} {A' B' : Type w} (f : S ⟶ T) (a : A → A') (b : B → B')
    (t : Tree S.Event A) (k : A → Tree S.Event B) (k' : A' → Tree T.Event B')
    (hk : ∀ z, k' (a z) = f.tree b (k z)) :
    f.tree b (t >>= k) = (f.tree a t >>= k') :=
  Proofs.tree_bind_map f a b t k k' hk

/-- Complete iteration commutes with a result and state map, across universes. -/
theorem Hom.tree_iter_map {A B : Type v} {A' B' : Type w} (f : S ⟶ T) (a : A → A') (b : B → B')
    (step : A → Tree S.Event (B ⊕ A)) (step' : A' → Tree T.Event (B' ⊕ A'))
    (hs : ∀ z, step' (a z) = f.tree (Sum.map b a) (step z)) (x : A) :
    f.tree b (Elgot.iter step x) = Elgot.iter step' (a x) :=
  Proofs.tree_iter_map f a b step step' hs x

end Silmaril.Elgot.ITree.Signature
