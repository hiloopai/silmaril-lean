module

public import Silmaril.SSA.Krishnaswami.Cat.Distributive.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Cat/Freyd.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Freyd categories with distributive coproducts and Elgot iteration (proofs.md §1.3)

A *Freyd category* over a cartesian category `V` is a category `K` with the same objects, an
identity-on-objects functor `J : V → K`, and an action of `V` on `K` that extends the product of
`V` along `J`.  The maps of `V` are the pure maps and the maps of `K` are the computations.

The definition here is the one by an action (`act Δ f`, written `Δ ⋉ f` in proofs.md), not the
one by a premonoidal structure on `K`.  The two are known to be equivalent; that equivalence is
not proved in this development.

* `Freyd V`: a Freyd category over a distributive category `V` in which `K` has the finite
  coproducts of `V` and `J` preserves them.
* `ElgotFreyd V`: such a Freyd category with an iteration operator `f : A → B + A ↦ f† : A → B`
  satisfying fixpoint, naturality, codiagonal, uniformity for the maps in the image of `J`, and
  compatibility with the action.

`SSA/Cat/FreydToIndexed.lean`, `SSA/Cat/IndexedToFreyd.lean` and `SSA/Cat/FreydEquiv.lean` show
that these are the indexed Freyd categories of `SSA/Cat/IndexedFreyd.lean`.

No category instance is declared on `K`: the objects of `K` are those of `V`, and composition is
a field, in diagram order.  The identity of `A` in `K` is `J (𝟙 A)`.
-/

@[expose] public section

universe w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

/-- A Freyd category over a distributive category `V`, with finite coproducts preserved by
`J` (proofs.md §1.3). -/
structure Freyd (V : Type u) [Category.{v} V] [CartesianMonoidalCategory V]
    [Distributive V] where
  /-- computations from `A` to `B`: the maps of `K` -/
  Hom : V → V → Type w
  /-- composition of computations, in diagram order -/
  comp {A B C : V} : Hom A B → Hom B C → Hom A C
  /-- the identity-on-objects functor `J : V → K` -/
  J {A B : V} : (A ⟶ B) → Hom A B
  /-- the action of `V` on `K`, `Δ ⋉ f`: run `f` beside a context `Δ` -/
  act (Δ : V) {A B : V} : Hom A B → Hom (Δ ⊗ A) (Δ ⊗ B)
  /-- copairing of computations -/
  copair {A B C : V} : Hom A C → Hom B C → Hom (A ⊕ₒ B) C
  /-- `K` is a category with identities `J (𝟙 A)` -/
  id_comp {A B : V} (f : Hom A B) : comp (J (𝟙 A)) f = f
  /-- `K` is a category with identities `J (𝟙 A)` -/
  comp_id {A B : V} (f : Hom A B) : comp f (J (𝟙 B)) = f
  /-- `K` is a category -/
  assoc {A B C D : V} (f : Hom A B) (g : Hom B C) (h : Hom C D) :
    comp (comp f g) h = comp f (comp g h)
  /-- `J` is a functor -/
  J_comp {A B C : V} (u : A ⟶ B) (v : B ⟶ C) : J (u ≫ v) = comp (J u) (J v)
  /-- the action is functorial in the computation -/
  act_comp (Δ : V) {A B C : V} (f : Hom A B) (g : Hom B C) :
    act Δ (comp f g) = comp (act Δ f) (act Δ g)
  /-- the action extends the product of `V` -/
  act_J (Δ : V) {A B : V} (u : A ⟶ B) : act Δ (J u) = J (Δ ◁ u)
  /-- the action is natural in the context: a pure map of contexts commutes with any
  computation run beside it -/
  act_natural {Δ' Δ A B : V} (u : Δ' ⟶ Δ) (f : Hom A B) :
    comp (J (u ▷ A)) (act Δ f) = comp (act Δ' f) (J (u ▷ B))
  /-- the action of the unit object is trivial -/
  act_unit {A B : V} (f : Hom A B) :
    comp (act (𝟙_ V) f) (J (λ_ B).hom) = comp (J (λ_ A).hom) f
  /-- the action of a product of contexts is the composite of the two actions -/
  act_assoc (Δ Δ' : V) {A B : V} (f : Hom A B) :
    comp (act (Δ ⊗ Δ') f) (J (α_ Δ Δ' B).hom) = comp (J (α_ Δ Δ' A).hom) (act Δ (act Δ' f))
  /-- `A ⊕ₒ B` is a coproduct in `K`, with injections `J inl` and `J inr` -/
  inl_copair {A B C : V} (f : Hom A C) (g : Hom B C) :
    comp (J (Distributive.inl A B)) (copair f g) = f
  /-- `A ⊕ₒ B` is a coproduct in `K`, with injections `J inl` and `J inr` -/
  inr_copair {A B C : V} (f : Hom A C) (g : Hom B C) :
    comp (J (Distributive.inr A B)) (copair f g) = g
  /-- uniqueness of copairing -/
  copair_ext {A B C : V} {h h' : Hom (A ⊕ₒ B) C}
    (hl : comp (J (Distributive.inl A B)) h = comp (J (Distributive.inl A B)) h')
    (hr : comp (J (Distributive.inr A B)) h = comp (J (Distributive.inr A B)) h') : h = h'
  /-- `𝟘` is initial in `K`; the map out of it is `J (Distributive.fromZero C)` -/
  zero_ext {C : V} (f g : Hom (𝟘_ V) C) : f = g

/-- A Freyd category with distributive coproducts and Elgot iteration (proofs.md §1.3).  The
five laws are those of a strong Elgot monad (proofs.md §1.8), with the action in place of the
strength. -/
structure ElgotFreyd (V : Type u) [Category.{v} V] [CartesianMonoidalCategory V]
    [Distributive V] extends Freyd.{w} V where
  /-- the iteration operator, `f†` -/
  dagger {A B : V} : Hom A (B ⊕ₒ A) → Hom A B
  /-- fixpoint: `f† = f ; [id, f†]` -/
  fixpoint {A B : V} (f : Hom A (B ⊕ₒ A)) :
    dagger f = comp f (copair (J (𝟙 B)) (dagger f))
  /-- naturality: `f† ; g = (f ; [g ; J inl, J inr])†` -/
  naturality {A B C : V} (f : Hom A (B ⊕ₒ A)) (g : Hom B C) :
    comp (dagger f) g =
      dagger (comp f (copair (comp g (J (Distributive.inl C A))) (J (Distributive.inr C A))))
  /-- codiagonal: `(f ; J [id, inr])† = (f†)†` -/
  codiagonal {A B : V} (f : Hom A ((B ⊕ₒ A) ⊕ₒ A)) :
    dagger (comp f (J (Distributive.desc (𝟙 (B ⊕ₒ A)) (Distributive.inr B A)))) =
      dagger (dagger f)
  /-- uniformity, for a map `h` of `V`: if `f ; J (id + h) = J h ; g` then `f† = J h ; g†` -/
  uniformity {A A' B : V} (f : Hom A (B ⊕ₒ A)) (g : Hom A' (B ⊕ₒ A')) (h : A ⟶ A')
    (hyp : comp f (J (Distributive.desc (Distributive.inl B A') (h ≫ Distributive.inr B A'))) =
      comp (J h) g) :
    dagger f = comp (J h) (dagger g)
  /-- strength: iteration commutes with the action, `Δ ⋉ f† = (Δ ⋉ f ; J δ)†` -/
  strength (Δ : V) {A B : V} (f : Hom A (B ⊕ₒ A)) :
    act Δ (dagger f) = dagger (comp (act Δ f) (J (Distributive.distl Δ B A)))

end SSA
