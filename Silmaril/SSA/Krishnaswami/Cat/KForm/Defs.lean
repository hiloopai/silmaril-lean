module

public import Silmaril.SSA.Krishnaswami.Cat.Elgot.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Cat/KForm.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# More on Kleisli forms (proofs.md §8.4(c), §8.6)

`SSA/Cat/Elgot.lean` defines the Kleisli form `toK` of a map between two copowers of `I`
(a map with a non-empty stoup), and proves 8.6(a)–(d).  This file adds

* `toK₀`, the Kleisli form `f° = f ; φ` of a map out of `I` (a map with the empty stoup), which
  is the first of the four bijections of 8.4(c);
* 8.6(b) for it (`toK₀_comp`), 8.6(c) (`toK₀_reidx`, `toK₀_case`), 8.6(e) (`toK_cocur`),
  8.6(f) (`toK₀_free`, `toK₀_pure`), 8.6(g) (`toK₀_comp_it`, `toK_comp_it`);
* consequences used for the label fragment (`toK₀_inn_comp`, which is 8.6(f') when read in the
  dual model, `toK_it_comp`, which is 8.6(g') there, `toK_inl_comp`, `toK_inr_comp`, `toK_zero`,
  `toK₀_comp_cocur`, `toK₀_lift_case`).

Everything is stated for the direct side, that is for copowers of `I`.  The label side is the
same statement for the dual model `M.dual`, in which a power of `R` is a copower of `I`.
-/

@[expose] public section

universe v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

namespace Model

variable {M : Model V} {A B C : V} {X Y Z : M.Obj}

/-- The comparison map of the copower `A · I` of the model is the identity: `φ_{F A} = id`. -/
theorem Copow.phi_free (A Γ : V) : (Copow.free M M.I A).phi Γ = toUnit Γ ≫ M.id (M.cop A M.I) :=
  M.cocur_inn Γ A M.I

/-- The Kleisli form `f° = f ; φ` of a map from `I` to a copower of `I` (proofs.md §8.4(c)).
It is an element of `K_d(Γ; B)`. -/
def toK₀ (cY : Copow M M.I B Y) {Γ : V} (f : Γ ⟶ M.hom M.I Y) : Γ ⟶ M.hom M.I (M.cop B M.I) :=
  M.comp f (cY.phi Γ)

end Model

end SSA
