module

public import Silmaril.Semantics.Categories.Freyd.ObjectLift.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Context.Iteration.Thms
public import Mathlib.CategoryTheory.HomCongr

/-! Compare the actual LetIter combinators across an object-only lift. -/

@[expose] public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.ObjectLift

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open CategoryTheory.FreydCategory.ObjectLift
  (cartesian symmetric premonoidal symmetricPremonoidal finiteCoproducts coprodIso
    monoidalDistributive premonoidalDistributive iteration elgot strongElgot)
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical
  (retainLeft bind pair splitMapCoprod caseWithContext contextualLoop)
open Silmaril.Isotope.LetIter.Semantics.Categorical
  (retainEnvironment routeEnvironment contextualStep
    retainEnvironment_pre retainEnvironment_comp retainLeft_pre_map)

universe u v p q w

set_option backward.isDefEq.respectTransparency false

attribute [local instance] uliftCategory finiteCoproducts

section Hom

variable {D : Type u} [Category.{v} D]

local notation "↓" => (ULift.downFunctor : ULift D ⥤ D)

/-- A comparison square between an arrow in the lifted category and an original arrow. -/
abbrev Comm {X Y : ULift.{w} D} {X' Y' : D} (a : X.down ≅ X') (b : Y.down ≅ Y')
    (f : X ⟶ Y) (g : X' ⟶ Y') : Prop := ↓.map f ≫ b.hom = a.hom ≫ g

theorem Comm.comp {X Y Z : ULift.{w} D} {X' Y' Z' : D}
    {a : X.down ≅ X'} {b : Y.down ≅ Y'} {c : Z.down ≅ Z'}
    {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (hf : Comm a b f f') (hg : Comm b c g g') : Comm a c (f ≫ g) (f' ≫ g') := by
  change ↓.map (f ≫ g) ≫ c.hom = a.hom ≫ (f' ≫ g')
  rw [Functor.map_comp, Category.assoc, hg, ← Category.assoc, hf, Category.assoc]

theorem Comm.iff_homCongr {X Y : ULift.{w} D} {X' Y' : D}
    (a : X.down ≅ X') (b : Y.down ≅ Y') (f : X ⟶ Y) (g : X' ⟶ Y') :
    Comm a b f g ↔ Iso.homCongr (C := D) a b f = g := by
  change ↓.map f ≫ b.hom = a.hom ≫ g ↔ _
  exact (a.inv_comp_eq).symm

theorem Comm.inv {X Y : ULift.{w} D} {X' Y' : D}
    {a : X.down ≅ X'} {b : Y.down ≅ Y'} {f : X ≅ Y} {g : X' ≅ Y'}
    (h : Comm a b f.hom g.hom) : Comm b a f.inv g.inv := by
  change (ULift.downFunctor.mapIso f).inv ≫ a.hom = b.hom ≫ g.inv
  apply (Iso.inv_comp_eq _).mpr
  change a.hom = ↓.map f.hom ≫ b.hom ≫ g.inv
  rw [← Category.assoc, h, Category.assoc, g.hom_inv_id, Category.comp_id]

variable [HasFiniteCoproducts D]

/-- Compare binary coproducts with the two original summands in order. -/
noncomputable def sumIso {X Y : ULift.{w} D} {X' Y' : D}
    (a : X.down ≅ X') (b : Y.down ≅ Y') : (X ⨿ Y).down ≅ X' ⨿ Y' :=
  (coprodIso X Y).symm ≪≫ coprod.mapIso a b

theorem comm_inl {X Y : ULift.{w} D} {X' Y' : D} (a : X.down ≅ X') (b : Y.down ≅ Y') :
    Comm a (sumIso a b) (coprod.inl : X ⟶ X ⨿ Y) (coprod.inl : X' ⟶ X' ⨿ Y') := by
  change ↓.map (coprod.inl : X ⟶ X ⨿ Y) ≫
    ((coprodIso X Y).inv ≫ coprod.map a.hom b.hom) = _
  rw [← Category.assoc]
  have h : ↓.map (coprod.inl : X ⟶ X ⨿ Y) ≫ (coprodIso X Y).inv =
      (coprod.inl : X.down ⟶ X.down ⨿ Y.down) := by
    erw [← inl_coprodComparison ↓ X Y, Category.assoc]
    change coprod.inl ≫ (coprodIso X Y).hom ≫ (coprodIso X Y).inv = _
    rw [Iso.hom_inv_id, Category.comp_id]
  erw [h, coprod.inl_map]

theorem comm_inr {X Y : ULift.{w} D} {X' Y' : D} (a : X.down ≅ X') (b : Y.down ≅ Y') :
    Comm b (sumIso a b) (coprod.inr : Y ⟶ X ⨿ Y) (coprod.inr : Y' ⟶ X' ⨿ Y') := by
  change ↓.map (coprod.inr : Y ⟶ X ⨿ Y) ≫
    ((coprodIso X Y).inv ≫ coprod.map a.hom b.hom) = _
  rw [← Category.assoc]
  have h : ↓.map (coprod.inr : Y ⟶ X ⨿ Y) ≫ (coprodIso X Y).inv =
      (coprod.inr : Y.down ⟶ X.down ⨿ Y.down) := by
    erw [← inr_coprodComparison ↓ X Y, Category.assoc]
    change coprod.inr ≫ (coprodIso X Y).hom ≫ (coprodIso X Y).inv = _
    rw [Iso.hom_inv_id, Category.comp_id]
  erw [h, coprod.inr_map]

/-- Extensionality against the lowered injections of the selected lifted sum. -/
theorem lower_sum_ext {X Y : ULift.{w} D} {Z : D} {f g : (X ⨿ Y).down ⟶ Z}
    (l : ↓.map (coprod.inl : X ⟶ X ⨿ Y) ≫ f = ↓.map (coprod.inl : X ⟶ X ⨿ Y) ≫ g)
    (r : ↓.map (coprod.inr : Y ⟶ X ⨿ Y) ≫ f = ↓.map (coprod.inr : Y ⟶ X ⨿ Y) ≫ g) :
    f = g := by
  apply (cancel_epi (coprodIso X Y).hom).mp
  apply coprod.hom_ext
  · rw [← Category.assoc, ← Category.assoc]
    erw [inl_coprodComparison ↓ X Y]
    exact l
  · rw [← Category.assoc, ← Category.assoc]
    erw [inr_coprodComparison ↓ X Y]
    exact r

theorem comm_desc {X Y Z : ULift.{w} D} {X' Y' Z' : D}
    {a : X.down ≅ X'} {b : Y.down ≅ Y'} {c : Z.down ≅ Z'}
    {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (hf : Comm a c f f') (hg : Comm b c g g') :
    Comm (sumIso a b) c (coprod.desc f g) (coprod.desc f' g') := by
  apply lower_sum_ext (X := X) (Y := Y)
  · change ↓.map (coprod.inl : X ⟶ X ⨿ Y) ≫ ↓.map (coprod.desc f g) ≫ _ =
      ↓.map (coprod.inl : X ⟶ X ⨿ Y) ≫ (sumIso a b).hom ≫ _
    rw [← Category.assoc, ← Functor.map_comp, coprod.inl_desc, ← Category.assoc]
    erw [comm_inl a b, Category.assoc, coprod.inl_desc]
    exact hf
  · change ↓.map (coprod.inr : Y ⟶ X ⨿ Y) ≫ ↓.map (coprod.desc f g) ≫ _ =
      ↓.map (coprod.inr : Y ⟶ X ⨿ Y) ≫ (sumIso a b).hom ≫ _
    rw [← Category.assoc, ← Functor.map_comp, coprod.inr_desc, ← Category.assoc]
    erw [comm_inr a b, Category.assoc, coprod.inr_desc]
    exact hg

end Hom

section Product

attribute [local instance] cartesian

open CartesianMonoidalCategory (fst snd lift)

variable {D : Type u} [Category.{v} D] [CartesianMonoidalCategory D]

/-- Compare tensor products using the two component isomorphisms. -/
def prodIso {X Y : ULift.{w} D} {X' Y' : D} (a : X.down ≅ X') (b : Y.down ≅ Y') :
    (X ⊗ Y).down ≅ X' ⊗ Y' :=
  a ⊗ᵢ b

theorem prodIso_eqToIso {X Y : ULift.{w} D} {X' Y' : D} (a : X.down = X') (b : Y.down = Y') :
    prodIso (X := X) (Y := Y) (eqToIso a) (eqToIso b) = eqToIso (congrArg₂ (· ⊗ ·) a b) := by
  cases a
  cases b
  apply Iso.ext
  simp [prodIso]

theorem comm_assoc_inv {X Y Z : ULift.{w} D} {X' Y' Z' : D}
    (a : X.down ≅ X') (b : Y.down ≅ Y') (c : Z.down ≅ Z') :
    Comm (prodIso a (prodIso b c)) (prodIso (prodIso a b) c) (α_ X Y Z).inv (α_ X' Y' Z').inv := by
  apply Comm.inv
  change (α_ X.down Y.down Z.down).hom ≫ (a.hom ⊗ₘ (b.hom ⊗ₘ c.hom)) =
    ((a.hom ⊗ₘ b.hom) ⊗ₘ c.hom) ≫ (α_ X' Y' Z').hom
  exact (MonoidalCategory.associator_naturality a.hom b.hom c.hom).symm

theorem comm_fst {X Y : ULift.{w} D} {X' Y' : D} (a : X.down ≅ X') (b : Y.down ≅ Y') :
    Comm (prodIso a b) a (fst X Y) (fst X' Y') := by
  change fst X.down Y.down ≫ a.hom = (a.hom ⊗ₘ b.hom) ≫ fst X' Y'
  rw [CartesianMonoidalCategory.tensorHom_fst]

theorem comm_snd {X Y : ULift.{w} D} {X' Y' : D} (a : X.down ≅ X') (b : Y.down ≅ Y') :
    Comm (prodIso a b) b (snd X Y) (snd X' Y') := by
  change snd X.down Y.down ≫ b.hom = (a.hom ⊗ₘ b.hom) ≫ snd X' Y'
  rw [CartesianMonoidalCategory.tensorHom_snd]

omit [CartesianMonoidalCategory D] in
theorem comm_id {X : ULift.{w} D} {X' : D} (a : X.down ≅ X') :
    Comm a a (𝟙 X) (𝟙 X') := by
  change 𝟙 X.down ≫ a.hom = a.hom ≫ 𝟙 X'
  simp

theorem comm_lift {X Y Z : ULift.{w} D} {X' Y' Z' : D}
    {a : X.down ≅ X'} {b : Y.down ≅ Y'} {c : Z.down ≅ Z'}
    {f : X ⟶ Y} {g : X ⟶ Z} {f' : X' ⟶ Y'} {g' : X' ⟶ Z'}
    (hf : Comm a b f f') (hg : Comm a c g g') :
    Comm a (prodIso b c) (lift f g) (lift f' g') := by
  let f₀ : X.down ⟶ Y.down := f
  let g₀ : X.down ⟶ Z.down := g
  change lift f₀ g₀ ≫ (b.hom ⊗ₘ c.hom) = a.hom ≫ lift f' g'
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
      CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst]
    exact hf
  · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
      CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_snd]
    exact hg

private theorem tensor_eq_lift {A B E F : D} (f : A ⟶ E) (g : B ⟶ F) :
    f ⊗ₘ g = lift (fst A B ≫ f) (snd A B ≫ g) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

theorem comm_tensor {X Y Z W : ULift.{w} D} {X' Y' Z' W' : D}
    {a : X.down ≅ X'} {b : Y.down ≅ Y'} {c : Z.down ≅ Z'} {d : W.down ≅ W'}
    {f : X ⟶ Z} {g : Y ⟶ W} {f' : X' ⟶ Z'} {g' : Y' ⟶ W'}
    (hf : Comm a c f f') (hg : Comm b d g g') :
    Comm (prodIso a b) (prodIso c d) (f ⊗ₘ g) (f' ⊗ₘ g') := by
  rw [tensor_eq_lift (D := ULift.{w} D) f g, tensor_eq_lift f' g']
  exact comm_lift ((comm_fst a b).comp hf) ((comm_snd a b).comp hg)

end Product

section Freyd

attribute [local instance] cartesian symmetric premonoidal symmetricPremonoidal
  monoidalDistributive premonoidalDistributive iteration elgot strongElgot

open CartesianMonoidalCategory (fst snd lift)

variable {V : Type u} {C : Type p} [Category.{v} V] [Category.{q} C]
  (J : V ⥤ C)

local notation "J₁" => CategoryTheory.FreydCategory.ObjectLift.functor J

/-- Compare computation arrows along pure endpoint comparisons. -/
abbrev CompComm {X Y : ULift.{w} V} {X' Y' : V} (a : X.down ≅ X') (b : Y.down ≅ Y')
    (f : (J₁).obj X ⟶ (J₁).obj Y) (g : J.obj X' ⟶ J.obj Y') : Prop :=
  Comm (X := (J₁).obj X) (Y := (J₁).obj Y) (J.mapIso a) (J.mapIso b) f g

theorem comm_map {X Y : ULift.{w} V} {X' Y' : V}
    {a : X.down ≅ X'} {b : Y.down ≅ Y'} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (h : Comm a b f g) : CompComm J a b ((J₁).map f) (J.map g) := by
  have e := congrArg (fun k : X.down ⟶ Y' => J.map k) h
  rw [Functor.map_comp, Functor.map_comp] at e
  exact e

variable
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] [StrongElgotFreydCategory J]

private theorem retainEnvironment_post_context {R X Y R' : V}
    (p : X ⟶ R) (f : J.obj X ⟶ J.obj Y) (a : R ⟶ R') :
    retainEnvironment J (p ≫ a) f = retainEnvironment J p f ≫ J.map (a ▷ Y) := by
  have e : lift (p ≫ a) (𝟙 X) = lift p (𝟙 X) ≫ a ▷ X := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  simp only [retainEnvironment, e, Functor.map_comp, Category.assoc, retainLeft_pre_map]

private theorem retainLeft_pure (R : V) {X Y : V} (f : X ⟶ Y) :
    retainLeft J (R := R) (J.map f) = J.map (R ◁ f) := by
  simp only [retainLeft, PremonoidalCategory.leftTensor, PremonoidalCategory.id_whiskerRight,
    Category.id_comp, Functor.StrongPremonoidal.tensor_naturality_right,
    Iso.inv_hom_id_assoc]

theorem comm_retainEnvironment {R X Y : ULift.{w} V} {R' X' Y' : V}
    {a : R.down ≅ R'} {b : X.down ≅ X'} {c : Y.down ≅ Y'}
    {p : X ⟶ R} {q : X' ⟶ R'} {f : (J₁).obj X ⟶ (J₁).obj Y} {g : J.obj X' ⟶ J.obj Y'}
    (hp : Comm b a p q) (hf : CompComm J b c f g) :
    CompComm J b (prodIso a c) (retainEnvironment J₁ p f) (retainEnvironment J q g) := by
  let p₀ : X.down ⟶ R.down := p
  let f₀ : J.obj X.down ⟶ J.obj Y.down := f
  have ep : p₀ ≫ a.hom = b.hom ≫ q := hp
  have ef : f₀ ≫ J.map c.hom = J.map b.hom ≫ g := hf
  change retainEnvironment J p₀ f₀ ≫ J.map (a.hom ⊗ₘ c.hom) =
    J.map b.hom ≫ retainEnvironment J q g
  rw [retainEnvironment_pre, ← ep, ← ef, retainEnvironment_comp, retainLeft_pure,
    retainEnvironment_post_context, Category.assoc, ← Functor.map_comp, MonoidalCategory.tensorHom_def]

theorem comm_bind {R A B : ULift.{w} V} {R' A' B' : V}
    {r : R.down ≅ R'} {a : A.down ≅ A'} {b : B.down ≅ B'}
    {f : (J₁).obj R ⟶ (J₁).obj A} {g : (J₁).obj (R ⊗ A) ⟶ (J₁).obj B}
    {f' : J.obj R' ⟶ J.obj A'} {g' : J.obj (R' ⊗ A') ⟶ J.obj B'}
    (hf : CompComm J r a f f') (hg : CompComm J (prodIso r a) b g g') :
    CompComm J r b (bind J₁ f g) (bind J f' g') :=
  (comm_retainEnvironment J (comm_id r) hf).comp hg

theorem comm_pair {R A B : ULift.{w} V} {R' A' B' : V}
    {r : R.down ≅ R'} {a : A.down ≅ A'} {b : B.down ≅ B'}
    {f : (J₁).obj R ⟶ (J₁).obj A} {g : (J₁).obj R ⟶ (J₁).obj B}
    {f' : J.obj R' ⟶ J.obj A'} {g' : J.obj R' ⟶ J.obj B'}
    (hf : CompComm J r a f f') (hg : CompComm J r b g g') :
    CompComm J r (prodIso a b) (pair J₁ f g) (pair J f' g') :=
  comm_bind J hf (comm_bind J ((comm_map J (comm_fst r a)).comp hg)
    (comm_map J (comm_lift ((comm_fst (prodIso r a) b).comp (comm_snd r a))
      (comm_snd (prodIso r a) b))))


section Routing

variable {D : Type u} {E : Type p} [Category.{v} D] [Category.{q} E]
  [CartesianMonoidalCategory D] [SymmetricCategory D]
  [PremonoidalCategory E] [SymmetricPremonoidalCategory E]
  [HasFiniteCoproducts D] [HasFiniteCoproducts E]
  [DistributiveTensor D] [DistributivePremonoidalCategory E]
  (K : D ⥤ E) [DistributiveFreydCategory K]

/-- The inverse of the actual route, obtained by routing the two injections forward. -/
private noncomputable def routeIso (R A B : D) :
    K.obj (R ⊗ A) ⨿ K.obj (R ⊗ B) ≅ K.obj (R ⊗ (A ⨿ B)) :=
  PreservesColimitPair.iso K (R ⊗ A) (R ⊗ B) ≪≫ K.mapIso (DistributiveTensor.leftIso R A B)

private theorem routeIso_hom (R A B : D) :
    (routeIso K R A B).hom = coprod.desc (K.map (R ◁ (coprod.inl : A ⟶ A ⨿ B)))
      (K.map (R ◁ (coprod.inr : B ⟶ A ⨿ B))) := by
  simp only [routeIso, Iso.trans_hom, PreservesColimitPair.iso_hom, Functor.mapIso_hom]
  apply coprod.hom_ext
  · rw [inl_coprodComparison_assoc, ← Functor.map_comp, coprod.inl_desc]
    exact congrArg K.map (DistributiveTensor.inl_leftHom R A B)
  · rw [inr_coprodComparison_assoc, ← Functor.map_comp, coprod.inr_desc]
    exact congrArg K.map (DistributiveTensor.inr_leftHom R A B)

private theorem routeIso_inv (R A B : D) :
    (routeIso K R A B).inv = routeEnvironment K R A B := by
  have h : (PreservesColimitPair.iso K (R ⊗ A) (R ⊗ B)).inv = splitMapCoprod K (R ⊗ A) (R ⊗ B) :=
    (IsIso.inv_eq_of_hom_inv_id (PreservesColimitPair.iso K (R ⊗ A) (R ⊗ B)).hom_inv_id).symm
  simp only [routeIso, Iso.trans_inv, Functor.mapIso_inv, routeEnvironment, h]

end Routing

private theorem comm_route {R A B : ULift.{w} V} {R' A' B' : V}
    (r : R.down ≅ R') (a : A.down ≅ A') (b : B.down ≅ B') :
    Comm (J.mapIso (prodIso r (sumIso a b)))
      (sumIso (X := (J₁).obj (R ⊗ A)) (Y := (J₁).obj (R ⊗ B))
        (J.mapIso (prodIso r a)) (J.mapIso (prodIso r b)))
      (routeEnvironment J₁ R A B) (routeEnvironment J R' A' B') := by
  rw [← routeIso_inv, ← routeIso_inv]
  apply Comm.inv
  rw [routeIso_hom, routeIso_hom]
  have left : Comm (prodIso r a) (prodIso r (sumIso a b))
      (R ◁ (coprod.inl : A ⟶ A ⨿ B)) (R' ◁ (coprod.inl : A' ⟶ A' ⨿ B')) := by
    rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom]
    exact comm_tensor (comm_id r) (comm_inl a b)
  have right : Comm (prodIso r b) (prodIso r (sumIso a b))
      (R ◁ (coprod.inr : B ⟶ A ⨿ B)) (R' ◁ (coprod.inr : B' ⟶ A' ⨿ B')) := by
    rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom]
    exact comm_tensor (comm_id r) (comm_inr a b)
  exact comm_desc (comm_map J left) (comm_map J right)

theorem comm_case {R A B D : ULift.{w} V} {R' A' B' D' : V}
    {r : R.down ≅ R'} {a : A.down ≅ A'} {b : B.down ≅ B'} {d : D.down ≅ D'}
    {f : (J₁).obj R ⟶ (J₁).obj (A ⨿ B)}
    {l : (J₁).obj (R ⊗ A) ⟶ (J₁).obj D} {g : (J₁).obj (R ⊗ B) ⟶ (J₁).obj D}
    {f' : J.obj R' ⟶ J.obj (A' ⨿ B')}
    {l' : J.obj (R' ⊗ A') ⟶ J.obj D'} {g' : J.obj (R' ⊗ B') ⟶ J.obj D'}
    (hf : CompComm J r (sumIso a b) f f') (hl : CompComm J (prodIso r a) d l l')
    (hg : CompComm J (prodIso r b) d g g') :
    CompComm J r d (caseWithContext J₁ f l g) (caseWithContext J f' l' g') := by
  have h := comm_bind J hf ((comm_route J r a b).comp (comm_desc hl hg))
  simpa only [caseWithContext, routeEnvironment, Category.assoc] using h

private theorem comm_iterate {X Y : ULift.{w} V} {X' Y' : V}
    {a : X.down ≅ X'} {b : Y.down ≅ Y'}
    {f : (J₁).obj X ⟶ (J₁).obj Y ⨿ (J₁).obj X} {g : J.obj X' ⟶ J.obj Y' ⨿ J.obj X'}
    (h : Comm (X := (J₁).obj X) (J.mapIso a)
      (sumIso (X := (J₁).obj Y) (Y := (J₁).obj X) (J.mapIso b) (J.mapIso a)) f g) :
    CompComm J a b (iterate f) (iterate g) := by
  let e := coprodIso ((J₁).obj Y) ((J₁).obj X)
  let fDown : J.obj X.down ⟶ ((J₁).obj Y ⨿ (J₁).obj X).down := f
  let f₀ : J.obj X.down ⟶ J.obj Y.down ⨿ J.obj X.down := fDown ≫ e.inv
  have h₀ : f₀ ≫ coprod.map (J.map b.hom) (J.map a.hom) = J.map a.hom ≫ g := by
    change fDown ≫ (e.inv ≫ coprod.map (J.map b.hom) (J.map a.hom)) =
      J.map a.hom ≫ g at h
    exact (Category.assoc _ _ _).trans h
  change iterate f₀ ≫ J.map b.hom = J.map a.hom ≫ iterate g
  rw [ElgotCategory.naturality]
  apply ElgotFreydCategory.uniformity (J := J)
  rw [Category.assoc]
  rw [coprod.map_map, Category.comp_id, Category.id_comp]
  exact h₀

theorem comm_contextualLoop {R A B : ULift.{w} V} {R' A' B' : V}
    {r : R.down ≅ R'} {a : A.down ≅ A'} {b : B.down ≅ B'}
    {f : (J₁).obj (R ⊗ A) ⟶ (J₁).obj (B ⨿ A)}
    {g : J.obj (R' ⊗ A') ⟶ J.obj (B' ⨿ A')}
    (h : CompComm J (prodIso r a) (sumIso b a) f g) :
    CompComm J (prodIso r a) b (contextualLoop J₁ f) (contextualLoop J g) := by
  have step := (comm_retainEnvironment J (comm_fst r a) h).comp (comm_route J r b a)
  have eq := (comm_iterate J step).comp (comm_map J (comm_snd r b))
  simpa only [contextualLoop, contextualStep, retainEnvironment, routeEnvironment, Category.assoc]
    using eq

end Freyd

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.ObjectLift
