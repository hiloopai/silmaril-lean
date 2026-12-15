module

public import Silmaril.SSA.Krishnaswami.Cat.ElgotMonad.Thms
public import Silmaril.SSA.Krishnaswami.Cat.FreydToIndexed.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Cat/MonadFreyd.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# A strong Elgot monad gives an Elgot Freyd category, hence an indexed one (proofs.md §1.9)

The Kleisli category of a strong monad `T` on a distributive category `V` is a Freyd category
over `V` in the sense of `SSA/Cat/Freyd.lean`, and a strong Elgot monad (proofs.md §1.8) gives a
Freyd category with Elgot iteration.  The indexed (Elgot) Freyd category of `T` is then a
corollary of the general result of `SSA/Cat/FreydToIndexed.lean` (proofs.md §1.4–§1.6): nothing
about sequencing or iteration in a context is proved here for monads.

* `StrongMonad.toFreyd T : Freyd V`: computations from `A` to `B` are the maps `A ⟶ T B`,
  composition is Kleisli composition `f ≫ g*`, `J v = v ≫ η` (this is `T.ret v`), the action is
  given by the strength, `Δ ⋉ f = (Δ ◁ f) ≫ τ`, and copairing is that of `V`.  The category
  laws and functoriality of `J` are the monad laws; the five laws of the action come from the
  five axioms of a strength (`act_comp` from `str_mu` and naturality in the value, `act_J` from
  `str_eta`, `act_natural` from naturality in the parameter, `act_unit` from `str_leftUnitor`,
  `act_assoc` from `str_associator`); the coproduct laws are those of `V`.
* `StrongElgotMonad.toElgotFreyd T : ElgotFreyd V`: the same, with `dagger := T.dagger`.  The
  five laws of `ElgotFreyd` are the five axioms of a strong Elgot monad (proofs.md,
  Definition 1.8), after rewriting the functor action `T w` as `(w ≫ η)*`.
* `StrongMonad.toIndexedFreyd T : IndexedFreyd V` and
  `StrongElgotMonad.toIndexedElgotFreyd T : IndexedElgotFreyd V`: the indexed (Elgot) Freyd
  category of `T`, with `Hom Δ A = (Δ ⟶ T A)`, `reidx u f = u ≫ f`, `pure v = v ≫ η`,
  `bind f g = ⟨id, f⟩ ≫ str ≫ g*`, copairing and `abort` those of `V`, and `iter g = ĝ†`.
  They are *defined* as `T.toFreyd.toIndexed` and `T.toElgotFreyd.toIndexed`, with each operation
  replaced by the explicit one above (`IndexedFreyd.copy`, `IndexedElgotFreyd.copy`), so all their
  laws are those of `Freyd.toIndexed` and `ElgotFreyd.toIndexed`.  The equations that justify the
  replacement are the "unfold 1.4" step of proofs.md §1.9: `J(u) ; f = u ; η ; f* = u ; f`
  (`toFreyd_toIndexed_reidx`), `J(d) ; (Δ ⋉ f) ; g = ⟨id, f⟩ ; τ ; g*`
  (`toFreyd_toIndexed_bind`), `J(δ) ; [g₁, g₂]` is the copairing in the context `Δ`
  (`toFreyd_toIndexed_case`), and the two loop bodies `ĝ` agree (`toElgotFreyd_hat`).
* `StrongMonad.toIndexedFreyd_eq : T.toIndexedFreyd = T.toFreyd.toIndexed` and
  `StrongElgotMonad.toIndexedElgotFreyd_eq : T.toIndexedElgotFreyd = T.toElgotFreyd.toIndexed`:
  the comparison, as equalities of structures.

The lemmas `toFreyd_*`, `toElgotFreyd_*`, `toIndexedFreyd_*` and `toIndexedElgotFreyd_*` unfold
each operation; all of them hold by `rfl`.
-/

@[expose] public section

universe v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace StrongMonad

open Distributive

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] (T : StrongMonad V)

/-! ### The laws of the action, for the strength -/

/-- Kleisli extension of a pure map is the functor action. -/
theorem ext_ret {X Y : V} (w : X ⟶ Y) : T.ext (T.ret w) = T.map w :=
  (T.map_eq_ext w).symm

/-- The identity of the Kleisli category is the unit. -/
theorem ext_ret_id (X : V) : T.ext (T.ret (𝟙 X)) = 𝟙 (T.obj X) := by
  rw [← unit_eq_ret, ext_unit]

/-- The action is functorial: this is the compatibility of the strength with Kleisli
extension. -/
theorem act_comp (Δ : V) {A B C : V} (f : A ⟶ T.obj B) (g : B ⟶ T.obj C) :
    Δ ◁ (f ≫ T.ext g) ≫ T.str Δ C = (Δ ◁ f ≫ T.str Δ B) ≫ T.ext (Δ ◁ g ≫ T.str Δ C) := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, T.whiskerLeft_ext_str, Category.assoc]

/-- The action extends the product of `V`: this is the compatibility of the strength with the
unit. -/
theorem act_ret (Δ : V) {A B : V} (u : A ⟶ B) :
    Δ ◁ T.ret u ≫ T.str Δ B = T.ret (Δ ◁ u) := by
  rw [ret, MonoidalCategory.whiskerLeft_comp, Category.assoc, T.whiskerLeft_unit_str, ret]

/-- The action is natural in the context: this is naturality of the strength in the
parameter. -/
theorem act_natural {Δ' Δ A B : V} (u : Δ' ⟶ Δ) (f : A ⟶ T.obj B) :
    T.ret (u ▷ A) ≫ T.ext (Δ ◁ f ≫ T.str Δ B) =
      (Δ' ◁ f ≫ T.str Δ' B) ≫ T.ext (T.ret (u ▷ B)) := by
  rw [ret_ext, ext_ret, Category.assoc, ← T.whiskerRight_str, whisker_exchange_assoc]

/-- The action of the unit object is trivial: this is the compatibility of the strength with
the left unitor. -/
theorem act_unit {A B : V} (f : A ⟶ T.obj B) :
    (𝟙_ V ◁ f ≫ T.str (𝟙_ V) B) ≫ T.ext (T.ret (λ_ B).hom) = T.ret (λ_ A).hom ≫ T.ext f := by
  rw [ret_ext, ext_ret, Category.assoc, T.str_leftUnitor, leftUnitor_naturality]

/-- The action of a product of contexts is the composite of the two actions: this is the
compatibility of the strength with the associator. -/
theorem act_assoc (Δ Δ' : V) {A B : V} (f : A ⟶ T.obj B) :
    ((Δ ⊗ Δ') ◁ f ≫ T.str (Δ ⊗ Δ') B) ≫ T.ext (T.ret (α_ Δ Δ' B).hom) =
      T.ret (α_ Δ Δ' A).hom ≫ T.ext (Δ ◁ (Δ' ◁ f ≫ T.str Δ' B) ≫ T.str Δ (Δ' ⊗ B)) := by
  rw [ret_ext, ext_ret, Category.assoc, T.str_associator, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, associator_naturality_right_assoc]

/-! ### The Freyd category of a strong monad -/

variable [Distributive V]

/-- The Freyd category of a strong monad on a distributive category (proofs.md §1.9): the
Kleisli category of `T`, with `J v = v ≫ η`, the action given by the strength, and the
coproducts of `V`. -/
def toFreyd : Freyd.{v} V where
  Hom A B := A ⟶ T.obj B
  comp f g := f ≫ T.ext g
  J v := T.ret v
  act Δ _ B f := Δ ◁ f ≫ T.str Δ B
  copair f g := desc f g
  id_comp f := by rw [ret_ext, Category.id_comp]
  comp_id f := by rw [ext_ret_id, Category.comp_id]
  assoc f g h := by rw [Category.assoc, ext_ext]
  J_comp u v := by rw [ret_ext, comp_ret]
  act_comp Δ _ _ _ f g := T.act_comp Δ f g
  act_J Δ _ _ u := T.act_ret Δ u
  act_natural u f := T.act_natural u f
  act_unit f := T.act_unit f
  act_assoc Δ Δ' _ _ f := T.act_assoc Δ Δ' f
  inl_copair f g := by rw [ret_ext, inl_desc]
  inr_copair f g := by rw [ret_ext, inr_desc]
  copair_ext hl hr := by
    rw [ret_ext, ret_ext] at hl hr
    exact desc_ext hl hr
  zero_ext f g := Distributive.zero_ext f g

@[simp] theorem toFreyd_Hom (A B : V) : T.toFreyd.Hom A B = (A ⟶ T.obj B) := rfl

theorem toFreyd_comp {A B C : V} (f : A ⟶ T.obj B) (g : B ⟶ T.obj C) :
    T.toFreyd.comp f g = f ≫ T.ext g := rfl

theorem toFreyd_J {A B : V} (v : A ⟶ B) : T.toFreyd.J v = v ≫ T.unit B := rfl

theorem toFreyd_J_eq_ret {A B : V} (v : A ⟶ B) : T.toFreyd.J v = T.ret v := rfl

theorem toFreyd_act (Δ : V) {A B : V} (f : A ⟶ T.obj B) :
    T.toFreyd.act Δ f = Δ ◁ f ≫ T.str Δ B := rfl

theorem toFreyd_copair {A B C : V} (f : A ⟶ T.obj C) (g : B ⟶ T.obj C) :
    T.toFreyd.copair f g = desc f g := rfl

/-! ### The indexed Freyd category of a strong monad

The operations of the indexed Freyd category `T.toFreyd.toIndexed` of the Freyd category of `T`,
computed: this is the second half of the proof of proofs.md §1.9. -/

section Indexed

variable {Δ Δ' A B C : V}

/-- Reindexing in `T.toFreyd.toIndexed` is precomposition: `J(u) ; f = u ; η ; f* = u ; f`. -/
theorem toFreyd_toIndexed_reidx (u : Δ' ⟶ Δ) (f : Δ ⟶ T.obj A) :
    T.toFreyd.toIndexed.reidx u f = u ≫ f :=
  T.ret_ext u f

/-- The pure computations of `T.toFreyd.toIndexed` are the maps `v ≫ η`. -/
theorem toFreyd_toIndexed_pure (v : Δ ⟶ A) : T.toFreyd.toIndexed.pure v = T.ret v := rfl

/-- Sequencing in `T.toFreyd.toIndexed` is Kleisli extension along the strength:
`J(d) ; (Δ ⋉ f) ; g = d ; (Δ × f) ; τ ; g* = ⟨id, f⟩ ; τ ; g*`. -/
theorem toFreyd_toIndexed_bind (f : Δ ⟶ T.obj A) (g : Δ ⊗ A ⟶ T.obj B) :
    T.toFreyd.toIndexed.bind f g = T.bind f g := by
  change T.ret (lift (𝟙 Δ) (𝟙 Δ)) ≫ T.ext ((Δ ◁ f ≫ T.str Δ A) ≫ T.ext g) = _
  rw [ret_ext, Category.assoc, lift_whiskerLeft_assoc, Category.id_comp, bind]

end Indexed

end StrongMonad

namespace StrongElgotMonad

open Distributive

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

variable (T : StrongElgotMonad V)

/-! ### The five axioms, in Kleisli form

Each is the axiom of the same name of `StrongElgotMonad`, with the functor action `T w`
written as the Kleisli extension `(w ≫ η)*` of a pure map, and precomposition with a pure map
`h` written as the Kleisli composite `(h ≫ η) ≫ (–)*`. -/

/-- fixpoint, in Kleisli form. -/
theorem fixpoint_ret {A B : V} (f : A ⟶ T.obj (B ⊕ₒ A)) :
    T.dagger f = f ≫ T.ext (desc (T.ret (𝟙 B)) (T.dagger f)) := by
  rw [← StrongMonad.unit_eq_ret]
  exact T.fixpoint f

/-- naturality, in Kleisli form. -/
theorem naturality_ret {A B C : V} (f : A ⟶ T.obj (B ⊕ₒ A)) (g : B ⟶ T.obj C) :
    T.dagger f ≫ T.ext g =
      T.dagger (f ≫ T.ext (desc (g ≫ T.ext (T.ret (inl C A))) (T.ret (inr C A)))) := by
  rw [StrongMonad.ext_ret]
  exact T.naturality f g

/-- codiagonal, in Kleisli form. -/
theorem codiagonal_ret {A B : V} (f : A ⟶ T.obj ((B ⊕ₒ A) ⊕ₒ A)) :
    T.dagger (f ≫ T.ext (T.ret (desc (𝟙 (B ⊕ₒ A)) (inr B A)))) = T.dagger (T.dagger f) := by
  rw [StrongMonad.ext_ret]
  exact T.codiagonal f

/-- uniformity, in Kleisli form. -/
theorem uniformity_ret {A A' B : V} (f : A ⟶ T.obj (B ⊕ₒ A)) (g : A' ⟶ T.obj (B ⊕ₒ A'))
    (h : A ⟶ A')
    (hyp : f ≫ T.ext (T.ret (desc (inl B A') (h ≫ inr B A'))) = T.ret h ≫ T.ext g) :
    T.dagger f = T.ret h ≫ T.ext (T.dagger g) := by
  rw [StrongMonad.ext_ret, StrongMonad.ret_ext] at hyp
  rw [StrongMonad.ret_ext]
  exact T.uniformity f g h hyp

/-- strength, in Kleisli form. -/
theorem strength_ret (Δ : V) {A B : V} (f : A ⟶ T.obj (B ⊕ₒ A)) :
    Δ ◁ T.dagger f ≫ T.str Δ B =
      T.dagger ((Δ ◁ f ≫ T.str Δ (B ⊕ₒ A)) ≫ T.ext (T.ret (distl Δ B A))) := by
  rw [StrongMonad.ext_ret, Category.assoc]
  exact T.strength Δ f

/-! ### The Freyd category with iteration of a strong Elgot monad -/

/-- The Freyd category with Elgot iteration of a strong Elgot monad (proofs.md §1.9): the
Freyd category `T.toStrongMonad.toFreyd` with `dagger := T.dagger`.  Each of the five laws is
the axiom of the same name of `StrongElgotMonad`. -/
def toElgotFreyd : ElgotFreyd.{v} V where
  toFreyd := T.toStrongMonad.toFreyd
  dagger f := T.dagger f
  fixpoint f := T.fixpoint_ret f
  naturality f g := T.naturality_ret f g
  codiagonal f := T.codiagonal_ret f
  uniformity f g h hyp := T.uniformity_ret f g h hyp
  strength Δ _ _ f := T.strength_ret Δ f

end StrongElgotMonad

end SSA
