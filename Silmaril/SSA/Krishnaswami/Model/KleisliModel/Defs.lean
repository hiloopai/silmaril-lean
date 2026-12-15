module

public import Silmaril.SSA.Krishnaswami.Model.Alg.Thms
public import Silmaril.SSA.Krishnaswami.Model.RelEEC.Thms
public import Silmaril.SSA.Krishnaswami.Cat.ModelProd.Thms
public import Silmaril.SSA.Krishnaswami.Cat.MonadFreyd.Thms
public import Silmaril.SSA.Krishnaswami.EEC.Sem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/KleisliModel.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Kleisli models over the category of types (proofs.md §8.10)

For a monad `T` on the category of types, with algebras `Alg T` (`SSA/Model/Alg.lean`), put

```
𝓜_T  =  (Type,  Alg × Algᵒᵖ,  I = (F 1, 1),  R = (1, F 1)).
```

* `KleisliModel.algModel T` is the model `(Type, Alg, F 1, 1)`: the computation category is
  `Alg T`, a map in context `Γ` is a `Γ`-indexed family of homomorphisms, and products,
  coproducts, powers and copowers are those of `SSA/Model/Alg.lean`.
* `KleisliModel.model T` is `𝓜_T`.  It is defined as the product (`Model.product`) of `algModel T`
  and its dual.  So an object is a pair `(P⁺, P⁻)`, `hom P Q = Alg(P⁺, Q⁺) × Alg(Q⁻, P⁻)`, and the
  connectives are componentwise as displayed in proofs.md (`model_hom`, `model_prod`, …, all
  by `rfl`).
* `KleisliModel.strength_apply`: a strength on a monad on types is the canonical one,
  `τ(δ, t) = T(x ↦ (δ, x))(t)` ("it has a unique strength").
* `KleisliModel.kdEquiv T` and `KleisliModel.klEquiv T`, for a strong monad `T`: the Kleisli
  structures `K_d` and `K_l` of `𝓜_T` are both isomorphic to the indexed Freyd category of `T`
  (`StrongMonad.toIndexedFreyd`, proofs.md §1.9).  On `K_d` the isomorphism sends `f` to
  `δ ↦ f(δ)⁺(η ∗)`, on `K_l` to `δ ↦ f(δ)⁻(η ∗)`, both read through the isomorphism
  `A · F 1 ≅ F A` (`copFree`, `freeCop`).
* `KleisliModel.elgotModel T`, for a strong Elgot monad `T` (`StrongElgotMonad (Type u)`, proofs.md
  §1.8): the Elgot model `𝓜_T`, with the iteration of `T` transported to `K_d` and to `K_l` along
  the two isomorphisms (`kdEquivElgot`, `klEquivElgot`).  `elgotModel_itD` and `elgotModel_itL`
  say that the isomorphisms commute with iteration.  `exists_elgotModel` is the proposition in
  one statement.
* `KleisliModel.interp`: the interpretation of a signature in `𝓜_T` with `⟦f⟧_d = ⟦f⟧_l = ⟦f⟧`.
  The last sentence of §8.10 (the two fragments are interpreted as in section 3) is in
  `SSA/Model/KleisliFragments.lean`.

What is taken from proofs.md §0.4 is constructed, not assumed: the products, powers, coproducts
and copowers of algebras are those of `SSA/Model/Alg.lean`, and "`F` preserves coproducts" enters
only as the isomorphism `A · F 1 ≅ F A`, proved here (`freeCop_copFree`, `copFree_freeCop`).

Universe levels: the value category is `Type u`, so `Model.Obj` must be a type in `Type (u + 1)`;
algebras with carrier in `Type u` form such a type, and homomorphisms form a type in `Type u`.
`Model` is used unchanged.
-/

@[expose] public section

universe u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

open TypeMonad

namespace KleisliModel

open TypeModel (hom_ext' congr_app)

/-! ## The model `(Type, Alg, F 1, 1)` -/

section Monad

variable (T : Monad (Type u))

/-- The model `(Type, Alg, F 1, 1)`: algebras and homomorphisms, with `I` the free algebra on one
generator and `R` the terminal algebra. -/
noncomputable def algModel : Model (Type u) where
  Obj := Alg T
  hom P Q := Alg.Hom P Q
  id P := ↾fun _ => Alg.Hom.id P
  comp f g := ↾fun γ => (f γ).comp (g γ)
  reidx_comp _ _ _ := rfl
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  I := Alg.free T PUnit
  R := Alg.unit T
  prod := Alg.prod
  pfst P Q := ↾fun _ => Alg.fst P Q
  psnd P Q := ↾fun _ => Alg.snd P Q
  pair f g := ↾fun γ => Alg.pair (f γ) (g γ)
  pair_fst _ _ := rfl
  pair_snd _ _ := rfl
  pair_ext h₁ h₂ := hom_ext' fun γ => Alg.pair_ext (congr_app h₁ γ) (congr_app h₂ γ)
  top := Alg.unit T
  bang P := ↾fun _ => Alg.bang P
  top_ext _ _ := hom_ext' fun _ => Alg.unit_ext _ _
  coprod := Alg.coprod
  cinl P Q := ↾fun _ => Alg.inl P Q
  cinr P Q := ↾fun _ => Alg.inr P Q
  copair f g := ↾fun γ => Alg.copair (f γ) (g γ)
  inl_copair _ _ := hom_ext' fun _ => Alg.inl_copair _ _
  inr_copair _ _ := hom_ext' fun _ => Alg.inr_copair _ _
  copair_ext h₁ h₂ := hom_ext' fun γ => Alg.copair_ext (congr_app h₁ γ) (congr_app h₂ γ)
  empty := Alg.init T
  init Q := ↾fun _ => Alg.fromInit Q
  empty_ext _ _ := hom_ext' fun _ => Alg.init_ext _ _
  pow A Q := Alg.pow A Q
  ev _ Q := ↾fun a => Alg.ev a Q
  cur g := ↾fun γ => Alg.cur fun a => g (γ, a)
  cur_ev _ := rfl
  pow_ext h := hom_ext' fun γ => Alg.pow_ext fun a => congr_app h (γ, a)
  cop A P := Alg.cop A P
  inn _ P := ↾fun a => Alg.inn a P
  cocur g := ↾fun γ => Alg.cocur fun a => g (γ, a)
  inn_cocur g := hom_ext' fun p => Alg.inn_cocur (fun a => g (p.1, a)) p.2
  cop_ext h := hom_ext' fun γ => Alg.cop_ext fun a => congr_app h (γ, a)

/-! ## `A · F 1 ≅ F A` -/

/-- The generator `η ∗` of the free algebra `F 1`. -/
def star : Alg.free T PUnit := eta T PUnit PUnit.unit

/-- The homomorphism `A · F 1 → F A` that sends the generator `η ∗` of the `a`-th copy to
`η a`. -/
noncomputable def copFree (A : Type u) : Alg.Hom (Alg.cop A (Alg.free T PUnit)) (Alg.free T A) :=
  Alg.cocur fun a => (Alg.free T A).lift fun _ => eta T A a

/-- The homomorphism `F A → A · F 1` that sends `η a` to the generator of the `a`-th copy. -/
noncomputable def freeCop (A : Type u) : Alg.Hom (Alg.free T A) (Alg.cop A (Alg.free T PUnit)) :=
  (Alg.cop A (Alg.free T PUnit)).lift fun a => Alg.inn a (Alg.free T PUnit) (star T)

theorem copFree_inn_star {A : Type u} (a : A) :
    copFree T A (Alg.inn a (Alg.free T PUnit) (star T)) = eta T A a :=
  (Alg.Hom.congr_apply
    (Alg.inn_cocur (fun a => (Alg.free T A).lift fun _ : PUnit => eta T A a) a) (star T)).trans
    (Alg.lift_eta _ _ _)

theorem freeCop_eta {A : Type u} (a : A) :
    freeCop T A (eta T A a) = Alg.inn a (Alg.free T PUnit) (star T) :=
  Alg.lift_eta _ _ _

theorem freeCop_copFree (A : Type u) :
    (freeCop T A).comp (copFree T A) = Alg.Hom.id (Alg.free T A) :=
  Alg.free_ext fun a => by
    change copFree T A (freeCop T A (eta T A a)) = eta T A a
    rw [freeCop_eta, copFree_inn_star]

/-! ## `K_d` of `(Type, Alg, F 1, 1)` and maps `Δ → T A` -/

/-- From `K_d` to the indexed Freyd category of `T`: `f ↦ (δ ↦ f(δ)(η ∗))`, read through
`A · F 1 ≅ F A`. -/
noncomputable def kdFwd {Δ A : Type u}
    (f : Δ ⟶ Alg.Hom (Alg.free T PUnit) (Alg.cop A (Alg.free T PUnit))) : Δ ⟶ T.obj A :=
  ↾fun δ => copFree T A (f δ (star T))

/-- From the indexed Freyd category of `T` to `K_d`: `k ↦ (δ ↦ ` the homomorphism `F 1 → A · F 1`
that sends `η ∗` to `k(δ))`. -/
noncomputable def kdInv {Δ A : Type u} (k : Δ ⟶ T.obj A) :
    Δ ⟶ Alg.Hom (Alg.free T PUnit) (Alg.cop A (Alg.free T PUnit)) :=
  ↾fun δ => (Alg.cop A (Alg.free T PUnit)).lift fun _ => freeCop T A (k δ)

/-- The terminal algebra receives exactly one family of homomorphisms from each algebra.  This
is the triviality of the other component of `𝓜_T`. -/
@[instance_reducible]
def trivUnit (P : Alg T) (Γ : Type u) : Unique (Γ ⟶ Alg.Hom P (Alg.unit T)) where
  default := ↾fun _ => Alg.bang P
  uniq _ := hom_ext' fun _ => Alg.unit_ext _ _

/-- The model `𝓜_T = (Type, Alg × Algᵒᵖ, I = (F 1, 1), R = (1, F 1))` of proofs.md §8.10. -/
noncomputable def model : Model (Type u) := (algModel T).product (algModel T).dual

end Monad

end KleisliModel

end SSA
