module

public import Silmaril.SSA.Krishnaswami.Cat.Model.Thms
public import Silmaril.SSA.Krishnaswami.Cat.IndexedToFreyd.Thms
public import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# The copower adjunction of Neel Krishnaswami's EEC† model

New construction for *ssa-v2*, `notes/lambda-iter-and-eec.md` §5.1.
Objects and contextual composition are those of `SSA.Model`.
-/

@[expose] public section

namespace Silmaril.SSA.StrongIndexed

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.SSA (Model Distributive)

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
variable (M : Model V)

/-- The underlying ordinary category has maps in the terminal context. -/
@[implicit_reducible] def Computation := M.Obj

instance : Category.{v} (Computation M) where
  Hom P Q := 𝟙_ V ⟶ M.hom P Q
  id := M.id
  comp := M.comp
  id_comp f := by simpa using M.id_comp f
  comp_id f := by simpa using M.comp_id f
  assoc := M.assoc

/-- Postcompose a generalized element of C(I,P) with an ordinary arrow. -/
def post {P Q : Computation M} (g : P ⟶ Q) : M.hom M.I P ⟶ M.hom M.I Q :=
  M.comp (𝟙 _) (toUnit _ ≫ g)

theorem comp_post {P Q : Computation M} {Γ : V} (f : Γ ⟶ M.hom M.I P) (g : P ⟶ Q) :
    f ≫ post M g = M.comp f (toUnit Γ ≫ g) := by
  rw [post, M.reidx_comp, Category.comp_id, comp_toUnit_assoc]

/-- The enriched hom from the chosen unit, as an ordinary functor. -/
@[implicit_reducible] def U : Computation M ⥤ V where
  obj := M.hom M.I
  map := post M
  map_id P := M.comp_id _
  map_comp f g := by
    rw [comp_post]
    change M.comp (𝟙 _) (toUnit _ ≫ M.comp f g) = _
    rw [M.reidx_comp, post, M.assoc]

/-- The free computation object. -/
@[implicit_reducible] def freeObj (A : V) : Computation M := M.cop A M.I

/-- Transpose along the universal family of generators. -/
@[implicit_reducible] def transpose (A : V) (P : Computation M) : (freeObj M A ⟶ P) ≃ (A ⟶ (U M).obj P) where
  toFun f := M.comp (M.inn A M.I) (toUnit A ≫ f)
  invFun g := M.cocur (snd (𝟙_ V) A ≫ g)
  left_inv f := by
    dsimp only
    rw [M.reidx_comp, comp_toUnit_assoc, toUnit_unique (toUnit _) (fst (𝟙_ V) A)]
    exact M.cocur_eta f
  right_inv g := by
    simpa [← Category.assoc, lift_snd] using M.comp_inn_cocur (toUnit A) (𝟙 A) (snd (𝟙_ V) A ≫ g)

theorem transpose_natural (A : V) (P Q : Computation M) (g : P ⟶ Q) (f : freeObj M A ⟶ P) :
    transpose M A Q (f ≫ g) = transpose M A P f ≫ (U M).map g := by
  change M.comp _ (toUnit A ≫ M.comp f g) = M.comp _ _ ≫ post M g
  rw [comp_post, M.reidx_comp, M.assoc]

/-- Copowering the unit is left adjoint to `U`. -/
@[implicit_reducible] def F : V ⥤ Computation M :=
  Adjunction.leftAdjointOfEquiv (transpose M) (transpose_natural M)

@[implicit_reducible] def adjunction : F M ⊣ U M :=
  Adjunction.adjunctionOfEquivLeft (transpose M) (transpose_natural M)

/-- The ordinary Mathlib monad of the adjunction. -/
@[implicit_reducible] def monad : CategoryTheory.Monad V := (adjunction M).toMonad

theorem monad_obj (A : V) : (monad M).obj A = M.hom M.I (M.cop A M.I) := rfl

theorem unit_eq (A : V) : (monad M).η.app A = M.inn A M.I :=
  M.comp_id (M.inn A M.I)

theorem homEquiv_eq (A : V) (P : Computation M) :
    (adjunction M).homEquiv A P = transpose M A P := by
  unfold adjunction Adjunction.adjunctionOfEquivLeft
  rw [Adjunction.mkOfHomEquiv_homEquiv]

/-- Pair the context with the result of running the generic computation. -/
def strength (Δ A : V) : Δ ⊗ (monad M).obj A ⟶ (monad M).obj (Δ ⊗ A) :=
  M.Kd.act Δ (B := A) (𝟙 ((monad M).obj A))

end Silmaril.SSA.StrongIndexed
