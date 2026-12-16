module

public import Silmaril.SSA.Krishnaswami9BA.Sig.Hom.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Restrict.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/Restrict.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# The restriction of a model along a morphism of signatures
(notes/concurrent/model.md 5.14; theorems.md (X0), (X2); plan decision 53)

A morphism `h : S → S'` of signatures and the sets of the base types of `S'` give the sets of the
base types of `S`: the set of `X` is the set of `h X`.  This file is the restriction `h*` of what a
model of `S'` has, and it uses `ActSig.Hom` and `Machine.restrict` of `RA/Atomic/Restrict`.

* `Ref.rebase f base'`: the sets of the base types, along `f`.
* `Ref.TyDen.toMap`, `Ref.TyDen.ofMap`: `⟦A⟧` over the sets along `f` and `⟦f A⟧` are the same
  set, by two maps that are inverse and equivariant.  `Ref.EnvDen.toMap`: the same for
  environments.
* `Sig.Hom.actHom h base'`: **a morphism of signatures gives a map of the signatures of actions**
  of the two models, an `ActSig.Hom`.
* `Ref.Model.restrict I' h flip hf loc hl`: **the restriction `h*I'` of a model**, for a morphism
  that keeps `flip` and `Loc`: the sets along `h`, the pure instructions of `I'` at the images, the
  machine `Machine.restrict`, the same names for locations.
* `Ref.Model.restrict_equivariant`, `restrict_noInvent`: (X2) for the machine of a model: the
  restriction of an equivariant machine is equivariant, and of one that invents no name invents
  no name.
* `Ref.Model.val_map`: **(X0) for values**: the value of the renaming of `v` in `I'` is the value
  of `v` in `h*I'`.

Not here: the locality of the actions of `h*I'` (not proved for `Machine.restrict` either); the
restriction of a model with threads and of the model of the logic; (X0) for regions and threads.
-/

@[expose] public section

namespace SSA

open Nom

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {B B' : Type}

/-- The sets of the base types along `f`: the set of `X` is the set of `f X`. -/
@[reducible]
def rebase (f : B → B') (base' : B' → Type) : B → Type := fun b => base' (f b)

instance rebase.nominal (f : B → B') (base' : B' → Type) [∀ b, Nominal 𝔸 (base' b)] (b : B) :
    Nominal 𝔸 (rebase f base' b) :=
  inferInstanceAs (Nominal 𝔸 (base' (f b)))

namespace TyDen

variable (f : B → B') (base' : B' → Type)

/-- An element of `⟦A⟧`, over the sets along `f`, as an element of `⟦f A⟧`. -/
def toMap : (A : Ty B) → TyDen (rebase f base') A → TyDen base' (A.map f)
  | .base _, a => a
  | .unit, a => a
  | .prod A A', a => (toMap A a.1, toMap A' a.2)
  | .zero, a => a
  | .sum A A', a => Sum.map (toMap A) (toMap A') a

/-- An element of `⟦f A⟧` as an element of `⟦A⟧`, over the sets along `f`. -/
def ofMap : (A : Ty B) → TyDen base' (A.map f) → TyDen (rebase f base') A
  | .base _, a => a
  | .unit, a => a
  | .prod A A', a => (ofMap A a.1, ofMap A' a.2)
  | .zero, a => a
  | .sum A A', a => Sum.map (ofMap A) (ofMap A') a

end TyDen

/-- An environment over the sets along `f`, as an environment of the image of the context. -/
def EnvDen.toMap (f : B → B') (base' : B' → Type) :
    (Γ : List (Ty B)) → EnvDen (rebase f base') Γ → EnvDen base' (Γ.map (Ty.map f))
  | [], γ => γ
  | A :: Γ, γ => (EnvDen.toMap f base' Γ γ.1, TyDen.toMap f base' A γ.2)

end Ref

end SSA
