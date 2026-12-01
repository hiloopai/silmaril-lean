module

public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Defs
import Silmaril.SSA.Isotope.LambdaSSA.Typing.Common.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.CfgReadback.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.CfgReadback.SlotMaps.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.LabelRenaming.Restriction.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Labels.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Dispatcher.Singleton.Thms
import Silmaril.SSA.Isotope.LetIter.Categorical.Context.Thms
import Silmaril.SSA.Isotope.LetIter.Categorical.Context.Naturality.Thms
import Silmaril.SSA.Isotope.LetIter.Categorical.Case.Thms

/-! # Compare exact denotation witnesses over free type codes -/

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Categorical.FreeCodes

open Silmaril Silmaril.Isotope.LambdaSSA
open Silmaril.Isotope.LambdaSSA.Semantics.Categorical
open Silmaril.Isotope.LetIter.Semantics.Categorical
  (TypeModel InstructionModel extend_postmap bind_pre_map case_postcomp routeEnvironment)
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical
  (bind pair caseWithContext extend splitMapCoprod retainedContext)
open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory

set_option backward.isDefEq.respectTransparency false

universe u v u₁ u₂ v₁ v₂
variable {κ : Type u} {V : Type u₁} [Category.{v₁} V] [CartesianMonoidalCategory V] [HasFiniteCoproducts V]
  (M : TypeModel (Ty κ) V)

/-- Interpret the common type as a pure map into each original type. -/
private noncomputable def typeMaps : (A B : Ty κ) →
    (M.obj (commonType A B) ⟶ M.obj A) × (M.obj (commonType A B) ⟶ M.obj B)
  | .base a, .base b => by
      classical
      exact if h : a = b then
        (eqToHom (congrArg M.obj (by simp [commonType, h])),
          eqToHom (congrArg M.obj (by simp [commonType, h])))
      else
        let emptyCast : M.obj (commonType (.base a) (.base b)) ⟶ M.obj (.empty : Ty κ) :=
          eqToHom (congrArg M.obj (by simp [commonType, h]))
        (emptyCast ≫ M.emptyIsInitial.to _, emptyCast ≫ M.emptyIsInitial.to _)
  | .unit, .unit => (𝟙 _, 𝟙 _)
  | .product A B, .product C D =>
      (((M.productIso (commonType A C) (commonType B D)).hom ≫
          ((typeMaps A C).1 ⊗ₘ (typeMaps B D).1) ≫ (M.productIso A B).inv),
        ((M.productIso (commonType A C) (commonType B D)).hom ≫
          ((typeMaps A C).2 ⊗ₘ (typeMaps B D).2) ≫ (M.productIso C D).inv))
  | .coprod A B, .coprod C D =>
      (((M.coprodIso (commonType A C) (commonType B D)).hom ≫
          coprod.map (typeMaps A C).1 (typeMaps B D).1 ≫ (M.coprodIso A B).inv),
        ((M.coprodIso (commonType A C) (commonType B D)).hom ≫
          coprod.map (typeMaps A C).2 (typeMaps B D).2 ≫ (M.coprodIso C D).inv))
  | .base _, .unit => (M.emptyIsInitial.to _, M.emptyIsInitial.to _)
  | .base _, .product _ _ => (M.emptyIsInitial.to _, M.emptyIsInitial.to _)
  | .base _, .coprod _ _ => (M.emptyIsInitial.to _, M.emptyIsInitial.to _)
  | .base _, .empty => (M.emptyIsInitial.to _, M.emptyIsInitial.to _)
  | .unit, .base _ => (M.emptyIsInitial.to _, M.emptyIsInitial.to _)
  | .unit, .product _ _ => (M.emptyIsInitial.to _, M.emptyIsInitial.to _)
  | .unit, .coprod _ _ => (M.emptyIsInitial.to _, M.emptyIsInitial.to _)
  | .unit, .empty => (M.emptyIsInitial.to _, M.emptyIsInitial.to _)
  | .product _ _, .base _ => (M.emptyIsInitial.to _, M.emptyIsInitial.to _)
  | .product _ _, .unit => (M.emptyIsInitial.to _, M.emptyIsInitial.to _)
  | .product _ _, .coprod _ _ => (M.emptyIsInitial.to _, M.emptyIsInitial.to _)
  | .product _ _, .empty => (M.emptyIsInitial.to _, M.emptyIsInitial.to _)
  | .coprod _ _, .base _ => (M.emptyIsInitial.to _, M.emptyIsInitial.to _)
  | .coprod _ _, .unit => (M.emptyIsInitial.to _, M.emptyIsInitial.to _)
  | .coprod _ _, .product _ _ => (M.emptyIsInitial.to _, M.emptyIsInitial.to _)
  | .coprod _ _, .empty => (M.emptyIsInitial.to _, M.emptyIsInitial.to _)
  | .empty, .base _ => (M.emptyIsInitial.to _, M.emptyIsInitial.to _)
  | .empty, .unit => (M.emptyIsInitial.to _, M.emptyIsInitial.to _)
  | .empty, .product _ _ => (M.emptyIsInitial.to _, M.emptyIsInitial.to _)
  | .empty, .coprod _ _ => (M.emptyIsInitial.to _, M.emptyIsInitial.to _)
  | .empty, .empty => (M.emptyIsInitial.to _, M.emptyIsInitial.to _)

private noncomputable abbrev leftTy (A B : Ty κ) := (typeMaps M A B).1
private noncomputable abbrev rightTy (A B : Ty κ) := (typeMaps M A B).2

private theorem productEq {A A' B B' : Ty κ} (h : A' = A) (k : B' = B) :
    (M.productIso A' B').hom ≫ (eqToHom (congrArg M.obj h) ⊗ₘ eqToHom (congrArg M.obj k)) ≫
      (M.productIso A B).inv =
    eqToHom (congrArg M.obj (congrArg₂ Ty.product h k)) := by
  subst A' B'
  change _ = 𝟙 (M.obj (Silmaril.product A B))
  simp

private theorem coprodEq {A A' B B' : Ty κ} (h : A' = A) (k : B' = B) :
    (M.coprodIso A' B').hom ≫ coprod.map (eqToHom (congrArg M.obj h)) (eqToHom (congrArg M.obj k)) ≫
      (M.coprodIso A B).inv =
    eqToHom (congrArg M.obj (congrArg₂ Ty.coprod h k)) := by
  subst A' B'
  change _ = 𝟙 (M.obj (Silmaril.coprod A B))
  simp

@[simp] private theorem typeMaps_diagonal (A : Ty κ) :
    typeMaps M A A = (eqToHom (congrArg M.obj (commonType_self A)),
      eqToHom (congrArg M.obj (commonType_self A))) := by
  induction A with
  | base a => simp [typeMaps]
  | unit => rfl
  | empty =>
      apply Prod.ext <;> apply IsInitial.hom_ext M.emptyIsInitial
  | product A B ihA ihB =>
      rw [typeMaps, ihA, ihB]
      exact Prod.ext (productEq M (commonType_self A) (commonType_self B)) (productEq M (commonType_self A) (commonType_self B))
  | coprod A B ihA ihB =>
      rw [typeMaps, ihA, ihB]
      exact Prod.ext (coprodEq M (commonType_self A) (commonType_self B)) (coprodEq M (commonType_self A) (commonType_self B))

private noncomputable def envMaps : (Γ Δ : VCtx (Ty κ)) → Γ.length = Δ.length →
    (ctxObj M (commonContext Γ Δ) ⟶ ctxObj M Γ) ×
      (ctxObj M (commonContext Γ Δ) ⟶ ctxObj M Δ)
  | [], [], _ => (𝟙 _, 𝟙 _)
  | A :: Γ, B :: Δ, h =>
      let tail := envMaps Γ Δ (Nat.succ.inj h)
      (tail.1 ⊗ₘ leftTy M A B, tail.2 ⊗ₘ rightTy M A B)
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

private theorem envMaps_diagonal (Γ : VCtx (Ty κ)) :
    envMaps M Γ Γ rfl = (eqToHom (congrArg (ctxObj M) (commonContext_self Γ)),
      eqToHom (congrArg (ctxObj M) (commonContext_self Γ))) := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih =>
      simp only [envMaps, ih, leftTy, rightTy, typeMaps_diagonal]
      have transport {U U' X X' : V} (h : U = U') (k : X = X') :
          eqToHom h ⊗ₘ eqToHom k = eqToHom (congrArg₂ (· ⊗ ·) h k) := by
        subst U' X'
        simp
      exact Prod.ext (transport _ _) (transport _ _)

private theorem envMaps_lookup {Γ Δ : VCtx (Ty κ)} (len : Γ.length = Δ.length)
    {i : Nat} {A B : Ty κ} (h : At Γ i A) (k : At Δ i B) :
    (envMaps M Γ Δ len).1 ≫ lookup M i h = lookup M i (common_lookup h k) ≫ leftTy M A B ∧
    (envMaps M Γ Δ len).2 ≫ lookup M i k = lookup M i (common_lookup h k) ≫ rightTy M A B := by
  induction Γ generalizing Δ i with
  | nil => simp [At] at h
  | cons a Γ ih =>
      cases Δ with
      | nil => simp at len
      | cons b Δ =>
          cases i with
          | zero =>
              have ha : a = A := Option.some.inj h
              have hb : b = B := Option.some.inj k
              subst a b
              simp [envMaps, lookup, CartesianMonoidalCategory.tensorHom_snd]
          | succ i =>
              obtain ⟨hl, hr⟩ := ih (Δ := Δ) (i := i) (Nat.succ.inj len) h k
              constructor
              · dsimp [envMaps, lookup, commonContext]
                rw [CartesianMonoidalCategory.tensorHom_fst_assoc, Category.assoc, hl]
              · dsimp [envMaps, lookup, commonContext]
                rw [CartesianMonoidalCategory.tensorHom_fst_assoc, Category.assoc, hr]

section Arrows

variable {C : Type u₂} [Category.{v₂} C] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  (J : V ⥤ C) [DistributiveFreydCategory J]

omit [CartesianMonoidalCategory V] [HasFiniteCoproducts V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C] [DistributiveFreydCategory J] in
private theorem post_square {E E' A A' B B' : V} {e : E ⟶ E'} {p : A ⟶ A'} {q : B ⟶ B'}
    {f : J.obj E ⟶ J.obj A} {f' : J.obj E' ⟶ J.obj A'}
    {g : A ⟶ B} {g' : A' ⟶ B'}
    (hf : f ≫ J.map p = J.map e ≫ f') (hg : g ≫ q = p ≫ g') :
    (f ≫ J.map g) ≫ J.map q = J.map e ≫ f' ≫ J.map g' := by
  rw [Category.assoc, ← J.map_comp, hg, J.map_comp, ← Category.assoc, hf, Category.assoc]

private theorem bind_square {E E' A A' B B' : V} (e : E ⟶ E') (p : A ⟶ A') (q : B ⟶ B')
    {f : J.obj E ⟶ J.obj A} {f' : J.obj E' ⟶ J.obj A'}
    {g : J.obj (E ⊗ A) ⟶ J.obj B} {g' : J.obj (E' ⊗ A') ⟶ J.obj B'}
    (hf : f ≫ J.map p = J.map e ≫ f')
    (hg : g ≫ J.map q = J.map (e ⊗ₘ p) ≫ g') :
    bind J f g ≫ J.map q = J.map e ≫ bind J f' g' := by
  rw [← bind_pre_map, ← hf]
  simp only [Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.bind, extend_postmap, Category.assoc, hg, ← J.map_comp_assoc,
    MonoidalCategory.tensorHom_def']

private theorem pair_square {E E' A A' B B' : V} (e : E ⟶ E') (p : A ⟶ A') (q : B ⟶ B')
    {f : J.obj E ⟶ J.obj A} {f' : J.obj E' ⟶ J.obj A'}
    {g : J.obj E ⟶ J.obj B} {g' : J.obj E' ⟶ J.obj B'}
    (hf : f ≫ J.map p = J.map e ≫ f')
    (hg : g ≫ J.map q = J.map e ≫ g') :
    pair J f g ≫ J.map (p ⊗ₘ q) = J.map e ≫ pair J f' g' := by
  unfold Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.pair
  apply bind_square J e p _ hf
  apply bind_square J (e ⊗ₘ p) q
  · simp only [retainedContext, Category.assoc, hg, ← J.map_comp_assoc,
      CartesianMonoidalCategory.tensorHom_fst]
  · rw [← J.map_comp, ← J.map_comp]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]

open SingletonDispatcher in
private theorem route_map {E E' A B A' B' : V} (e : E ⟶ E') (l : A ⟶ A') (r : B ⟶ B') :
    routeEnvironment J E A B ≫ coprod.map (J.map (e ⊗ₘ l)) (J.map (e ⊗ₘ r)) =
      J.map (e ⊗ₘ coprod.map l r) ≫ routeEnvironment J E' A' B' := by
  let route := routeEnvironment J E A B
  have : IsIso route := by dsimp only [route, routeEnvironment, splitMapCoprod]; infer_instance
  have hl : coprod.inl ≫ inv route = J.map (E ◁ (coprod.inl : A ⟶ A ⨿ B)) := by
    rw [← route_inl J, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hr : coprod.inr ≫ inv route = J.map (E ◁ (coprod.inr : B ⟶ A ⨿ B)) := by
    rw [← route_inr J, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  apply (cancel_epi (inv route)).mp
  change inv route ≫ route ≫ _ = _
  rw [IsIso.inv_hom_id_assoc]
  apply coprod.hom_ext
  · rw [coprod.inl_map, reassoc_of% hl, ← J.map_comp_assoc]
    have h : (E ◁ (coprod.inl : A ⟶ A ⨿ B)) ≫ (e ⊗ₘ coprod.map l r) =
      (e ⊗ₘ l) ≫ (E' ◁ coprod.inl) := by
      simp only [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id, coprod.inl_map]
    rw [h, J.map_comp_assoc, route_inl J]
  · rw [coprod.inr_map, reassoc_of% hr, ← J.map_comp_assoc]
    have h : (E ◁ (coprod.inr : B ⟶ A ⨿ B)) ≫ (e ⊗ₘ coprod.map l r) =
      (e ⊗ₘ r) ≫ (E' ◁ coprod.inr) := by
      simp only [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id, coprod.inr_map]
    rw [h, J.map_comp_assoc, route_inr J]

private theorem case_square {E E' A B A' B' Y Y' : V} (e : E ⟶ E') (l : A ⟶ A') (r : B ⟶ B')
    (q : Y ⟶ Y') {f : J.obj E ⟶ J.obj (A ⨿ B)} {f' : J.obj E' ⟶ J.obj (A' ⨿ B')}
    {g : J.obj (E ⊗ A) ⟶ J.obj Y} {g' : J.obj (E' ⊗ A') ⟶ J.obj Y'}
    {h : J.obj (E ⊗ B) ⟶ J.obj Y} {h' : J.obj (E' ⊗ B') ⟶ J.obj Y'}
    (hf : f ≫ J.map (coprod.map l r) = J.map e ≫ f')
    (hg : g ≫ J.map q = J.map (e ⊗ₘ l) ≫ g')
    (hh : h ≫ J.map q = J.map (e ⊗ₘ r) ≫ h') :
    caseWithContext J f g h ≫ J.map q = J.map e ≫ caseWithContext J f' g' h' := by
  rw [case_postcomp, hg, hh]
  simp only [caseWithContext, ← Category.assoc (J.map (DistributiveTensor.leftIso _ _ _).inv)]
  have diagram :
      (routeEnvironment J E A B ≫ coprod.desc (J.map (e ⊗ₘ l) ≫ g') (J.map (e ⊗ₘ r) ≫ h')) ≫
        J.map (𝟙 Y') = J.map (e ⊗ₘ coprod.map l r) ≫
        (routeEnvironment J E' A' B' ≫ coprod.desc g' h') := by
    rw [J.map_id, Category.comp_id, ← coprod.map_desc, ← Category.assoc, route_map, Category.assoc]
  simpa only [J.map_id, Category.comp_id, routeEnvironment] using
    bind_square J e (coprod.map l r) (𝟙 _) hf diagram
end Arrows

section Terms
variable {C : Type u₂} [Category.{v₂} C] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  (J : V ⥤ C) [DistributiveFreydCategory J]
  {Φ : Type v} [HasTy Φ (Ty κ)] [InstructionModel J M Φ]

private theorem cast_result {Γ : VCtx (Ty κ)} {t : Tm Φ} {A B : Ty κ}
    (eq : A = B) {ht : t.HasType Γ A} {f : J.obj (ctxObj M Γ) ⟶ J.obj (M.obj A)}
    (d : Denotes J M ht f) :
    Denotes J M (eq ▸ ht) (f ≫ J.map (eqToHom (congrArg M.obj eq))) := by
  subst B
  simpa using d

private theorem op_common {Γ Δ : VCtx (Ty κ)} (len : Γ.length = Δ.length)
    {t : Tm Φ} {op : Φ}
    {ha : t.HasType (commonContext Γ Δ) (commonType (instrSrc op) (instrSrc op))}
    {m : J.obj (ctxObj M (commonContext Γ Δ)) ⟶ J.obj (M.obj (commonType (instrSrc op) (instrSrc op)))}
    (dm : Denotes J M ha m)
    (f : J.obj (ctxObj M Γ) ⟶ J.obj (M.obj (instrSrc op)))
    (g : J.obj (ctxObj M Δ) ⟶ J.obj (M.obj (instrSrc op)))
    (hl : m ≫ J.map (leftTy M (instrSrc op) (instrSrc op)) = J.map (envMaps M Γ Δ len).1 ≫ f)
    (hr : m ≫ J.map (rightTy M (instrSrc op) (instrSrc op)) = J.map (envMaps M Γ Δ len).2 ≫ g) :
    ∃ (hm : (Tm.op op t).HasType (commonContext Γ Δ) (commonType (instrTrg op) (instrTrg op)))
      (n : J.obj (ctxObj M (commonContext Γ Δ)) ⟶ J.obj (M.obj (commonType (instrTrg op) (instrTrg op)))),
      Denotes J M hm n ∧
      n ≫ J.map (leftTy M (instrTrg op) (instrTrg op)) =
        J.map (envMaps M Γ Δ len).1 ≫ f ≫ InstructionModel.denote op ∧
      n ≫ J.map (rightTy M (instrTrg op) (instrTrg op)) =
        J.map (envMaps M Γ Δ len).2 ≫ g ≫ InstructionModel.denote op := by
  let src := commonType_self (instrSrc (τ := Ty κ) op)
  let trg := commonType_self (instrTrg (τ := Ty κ) op)
  have da := cast_result M J src dm
  have dop : Denotes J M (Tm.HasType.op (f := op) (src ▸ ha))
      ((m ≫ J.map (eqToHom (congrArg M.obj src))) ≫ InstructionModel.denote op) :=
    .op da
  have nb := cast_result M J trg.symm dop
  refine ⟨_, _, nb, ?_, ?_⟩
  · simp only [leftTy, typeMaps_diagonal] at hl ⊢
    rw [Category.assoc, ← J.map_comp, eqToHom_trans, eqToHom_refl, J.map_id, Category.comp_id]
    exact congrArg (· ≫ InstructionModel.denote op) hl |>.trans (Category.assoc _ _ _)
  · simp only [rightTy, typeMaps_diagonal] at hr ⊢
    rw [Category.assoc, ← J.map_comp, eqToHom_trans, eqToHom_refl, J.map_id, Category.comp_id]
    exact congrArg (· ≫ InstructionModel.denote op) hr |>.trans (Category.assoc _ _ _)

private noncomputable def unpack (Γ : VCtx (Ty κ)) (A B : Ty κ) :
    ctxObj M Γ ⊗ M.obj (Silmaril.product A B) ⟶ ctxObj M (B :: A :: Γ) :=
  ((𝟙 _) ⊗ₘ (M.productIso A B).hom) ≫ (ctxPairIso M Γ A B).hom

omit [SymmetricCategory V] [DistributiveTensor V] in
private theorem unpack_square {Γ Δ : VCtx (Ty κ)} {A B A' B' : Ty κ}
    (e : ctxObj M Γ ⟶ ctxObj M Δ) (p : M.obj A ⟶ M.obj A') (q : M.obj B ⟶ M.obj B')
    (k : M.obj (Silmaril.product A B) ⟶ M.obj (Silmaril.product A' B'))
    (hk : (M.productIso A B).hom ≫ (p ⊗ₘ q) = k ≫ (M.productIso A' B').hom) :
    unpack M Γ A B ≫ ((e ⊗ₘ p) ⊗ₘ q) = (e ⊗ₘ k) ≫ unpack M Δ A' B' := by
  unfold unpack ctxPairIso
  dsimp only [Iso.symm_hom]
  rw [Category.assoc, ← MonoidalCategory.associator_inv_naturality,
    ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, hk]
  simp only [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]

private theorem unpack_bind_square {Γ Δ : VCtx (Ty κ)} {A B A' B' : Ty κ} {Y Y' : V}
    (e : ctxObj M Γ ⟶ ctxObj M Δ) (p : M.obj A ⟶ M.obj A') (q : M.obj B ⟶ M.obj B')
    (k : M.obj (Silmaril.product A B) ⟶ M.obj (Silmaril.product A' B')) (out : Y ⟶ Y')
    {f : J.obj (ctxObj M Γ) ⟶ J.obj (M.obj (Silmaril.product A B))}
    {f' : J.obj (ctxObj M Δ) ⟶ J.obj (M.obj (Silmaril.product A' B'))}
    {g : J.obj (ctxObj M (B :: A :: Γ)) ⟶ J.obj Y}
    {g' : J.obj (ctxObj M (B' :: A' :: Δ)) ⟶ J.obj Y'}
    (hf : f ≫ J.map k = J.map e ≫ f')
    (hg : g ≫ J.map out = J.map ((e ⊗ₘ p) ⊗ₘ q) ≫ g')
    (hk : (M.productIso A B).hom ≫ (p ⊗ₘ q) = k ≫ (M.productIso A' B').hom) :
    bind J f (J.map ((𝟙 _) ⊗ₘ (M.productIso A B).hom) ≫ J.map (ctxPairIso M Γ A B).hom ≫ g) ≫
      J.map out = J.map e ≫
      bind J f' (J.map ((𝟙 _) ⊗ₘ (M.productIso A' B').hom) ≫ J.map (ctxPairIso M Δ A' B').hom ≫ g') := by
  simp only [← J.map_comp_assoc]
  apply bind_square J e k out hf
  rw [Category.assoc, hg, ← J.map_comp_assoc, ← J.map_comp_assoc]
  exact congrArg (fun x => J.map x ≫ g') (unpack_square M e p q k hk)

private theorem term_common {Γ Δ : VCtx (Ty κ)} (len : Γ.length = Δ.length)
    {t : Tm Φ} {A B : Ty κ} {ht : t.HasType Γ A} {hs : t.HasType Δ B}
    {f : J.obj (ctxObj M Γ) ⟶ J.obj (M.obj A)}
    {g : J.obj (ctxObj M Δ) ⟶ J.obj (M.obj B)}
    (d : Denotes J M ht f) (e : Denotes J M hs g) :
    ∃ (hm : t.HasType (commonContext Γ Δ) (commonType A B))
      (m : J.obj (ctxObj M (commonContext Γ Δ)) ⟶ J.obj (M.obj (commonType A B))),
      Denotes J M hm m ∧
      m ≫ J.map (leftTy M A B) = J.map (envMaps M Γ Δ len).1 ≫ f ∧
      m ≫ J.map (rightTy M A B) = J.map (envMaps M Γ Δ len).2 ≫ g := by
  induction d generalizing Δ B with
  | var h =>
      cases e with
      | var k =>
          obtain ⟨hl, hr⟩ := envMaps_lookup M len h k
          exact ⟨_, _, Denotes.var (common_lookup h k),
            by rw [← J.map_comp, ← J.map_comp, hl],
            by rw [← J.map_comp, ← J.map_comp, hr]⟩
  | op da ih =>
      cases e with
      | op ea =>
          obtain ⟨_, _, dm, hl, hr⟩ := ih len ea
          exact op_common M J len dm _ _ hl hr
  | let₁ da db iha ihb =>
      cases e with
      | let₁ ea eb =>
          obtain ⟨_, _, ma, hla, hra⟩ := iha len ea
          obtain ⟨_, _, mb, hlb, hrb⟩ := ihb (by simp [len]) eb
          exact ⟨_, _, Denotes.let₁ ma mb,
            bind_square J _ _ _ hla hlb, bind_square J _ _ _ hra hrb⟩
  | pair da db iha ihb =>
      cases e with
      | pair ea eb =>
          obtain ⟨_, _, ma, hla, hra⟩ := iha len ea
          obtain ⟨_, _, mb, hlb, hrb⟩ := ihb len eb
          refine ⟨_, _, Denotes.pair ma mb, ?_, ?_⟩
          · apply post_square J (pair_square J _ _ _ hla hlb)
            simp [leftTy, typeMaps]
          · apply post_square J (pair_square J _ _ _ hra hrb)
            simp [rightTy, typeMaps]
  | unit =>
      cases e
      refine ⟨_, _, Denotes.unit, ?_, ?_⟩ <;>
        simp only [leftTy, rightTy, typeMaps_diagonal, eqToHom_refl,
          J.map_id, Category.comp_id, ← J.map_comp, CartesianMonoidalCategory.comp_toUnit_assoc]
  | let₂ da db iha ihb =>
      cases e with
      | let₂ ea eb =>
          obtain ⟨_, _, ma, hla, hra⟩ := iha len ea
          obtain ⟨_, _, mb, hlb, hrb⟩ := ihb (by simp [len]) eb
          refine ⟨_, _, Denotes.let₂ ma mb, ?_, ?_⟩
          · apply unpack_bind_square M J _ _ _ _ _ hla hlb
            simp [leftTy, typeMaps]
          · apply unpack_bind_square M J _ _ _ _ _ hra hrb
            simp [rightTy, typeMaps]
  | inl da ih =>
      cases e with
      | inl ea =>
          obtain ⟨_, _, ma, hl, hr⟩ := ih len ea
          refine ⟨_, _, Denotes.inl ma, ?_, ?_⟩
          · apply post_square J hl
            simp [leftTy, typeMaps]
          · apply post_square J hr
            simp [rightTy, typeMaps]
  | inr da ih =>
      cases e with
      | inr ea =>
          obtain ⟨_, _, ma, hl, hr⟩ := ih len ea
          refine ⟨_, _, Denotes.inr ma, ?_, ?_⟩
          · apply post_square J hl
            simp [leftTy, typeMaps]
          · apply post_square J hr
            simp [rightTy, typeMaps]
  | case da dl dr iha ihl ihr =>
      cases e with
      | case ea el er =>
          obtain ⟨_, _, ma, hla, hra⟩ := iha len ea
          obtain ⟨_, _, ml, hll, hrl⟩ := ihl (by simp [len]) el
          obtain ⟨_, _, mr, hlr, hrr⟩ := ihr (by simp [len]) er
          refine ⟨_, _, Denotes.case ma ml mr, ?_, ?_⟩
          · apply case_square J _ _ _ _ (post_square J hla ?_) hll hlr
            simp [leftTy, typeMaps]
          · apply case_square J _ _ _ _ (post_square J hra ?_) hrl hrr
            simp [rightTy, typeMaps]
  | abort da ih =>
      cases e with
      | abort ea =>
          obtain ⟨_, _, ma, hl, hr⟩ := ih len ea
          refine ⟨_, _, Denotes.abort ma, ?_, ?_⟩
          · apply post_square J hl
            apply M.emptyIsInitial.hom_ext
          · apply post_square J hr
            apply M.emptyIsInitial.hom_ext

theorem termCoherent : TypingCoherent (Φ := Φ) J M := by
  constructor
  intro Γ t A ht f g d e
  obtain ⟨_, _, _, hl, hr⟩ := term_common M J rfl d e
  rw [envMaps_diagonal] at hl hr
  simp only [leftTy, rightTy, typeMaps_diagonal] at hl hr
  exact (cancel_epi (J.map (eqToHom (congrArg (ctxObj M) (commonContext_self Γ))))).mp
    (hl.symm.trans hr)

end Terms

section Labels

private theorem common_length {L K : LCtx (Ty κ)} (len : L.length = K.length) :
    (commonContext L K).length = L.length := by
  simp [commonContext, len]

private theorem common_get {L K : LCtx (Ty κ)} (len : L.length = K.length)
    (i : Fin (commonContext L K).length) :
    (commonContext L K).get i =
      commonType (L.get (i.cast (common_length len))) (K.get (i.cast (common_length len |>.trans len))) := by
  simp [commonContext, List.getElem_zipWith]

private noncomputable def labelMaps {L K : LCtx (Ty κ)} (len : L.length = K.length) :
    (labelObj M (commonContext L K) ⟶ labelObj M L) ×
      (labelObj M (commonContext L K) ⟶ labelObj M K) :=
  (Sigma.desc (fun i =>
    let j := i.cast (common_length len)
    let k := i.cast (common_length len |>.trans len)
    eqToHom (congrArg M.obj (common_get len i)) ≫ leftTy M (L.get j) (K.get k) ≫
      labelInject M j (labelAt_get L j)),
   Sigma.desc (fun i =>
    let j := i.cast (common_length len)
    let k := i.cast (common_length len |>.trans len)
    eqToHom (congrArg M.obj (common_get len i)) ≫ rightTy M (L.get j) (K.get k) ≫
      labelInject M k (labelAt_get K k)))

private theorem get_eq_of_at {L : LCtx (Ty κ)} {i : Nat} {A : Ty κ}
    (h : At L i A) : ∃ t : i < L.length, L.get ⟨i, t⟩ = A := by
  exact List.getElem?_eq_some_iff.mp h

private theorem labelInject_coord {L : LCtx (Ty κ)} {A : Ty κ} (i : Fin L.length)
    (h : At L i A) (eq : A = L.get i) :
    labelInject M i h = eqToHom (congrArg M.obj eq) ≫ Sigma.ι (fun j : Fin L.length => M.obj (L.get j)) i := by
  unfold labelInject
  rfl

private theorem labelMaps_inject {L K : LCtx (Ty κ)} (len : L.length = K.length)
    {i : Nat} {A B : Ty κ} (h : At L i A) (k : At K i B) :
    labelInject M i (common_lookup h k) ≫ (labelMaps M len).1 = leftTy M A B ≫ labelInject M i h ∧
    labelInject M i (common_lookup h k) ≫ (labelMaps M len).2 = rightTy M A B ≫ labelInject M i k := by
  obtain ⟨hi, hA⟩ := get_eq_of_at h
  obtain ⟨ki, hB⟩ := get_eq_of_at k
  subst A B
  let j : Fin (commonContext L K).length := ⟨i, by simpa only [common_length len] using hi⟩
  have coord := labelInject_coord M j (common_lookup h k) (common_get len j).symm
  constructor
  · rw [coord]
    dsimp only [labelMaps]
    rw [Category.assoc, Sigma.ι_comp_desc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl
  · rw [coord]
    dsimp only [labelMaps]
    rw [Category.assoc, Sigma.ι_comp_desc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl

private theorem labelInject_change {L K : LCtx (Ty κ)} (e : L = K) {i : Nat} {A : Ty κ}
    (h : At L i A) :
    labelInject M i h ≫ eqToHom (congrArg (labelObj M) e) = labelInject M i (e ▸ h) := by
  subst K
  simp

private theorem labelMaps_diagonal (L : LCtx (Ty κ)) :
    labelMaps M (L := L) (K := L) rfl =
      (eqToHom (congrArg (labelObj M) (commonContext_self L)),
       eqToHom (congrArg (labelObj M) (commonContext_self L))) := by
  apply Prod.ext
  all_goals
    apply labelHom_ext M
    intro i A h
    obtain ⟨bound, hx⟩ := get_eq_of_at h
    subst A
    let j : Fin (commonContext L L).length := ⟨i, bound⟩
    let k := j.cast (common_length (L := L) rfl)
    rw [labelInject_change M (commonContext_self L), labelInject_coord M j h rfl, eqToHom_refl, Category.id_comp]
    dsimp only [labelMaps, Prod.fst, Prod.snd]
    rw [Sigma.ι_comp_desc]
    simp only [leftTy, rightTy, typeMaps_diagonal, eqToHom_trans_assoc]
    have dst : At L i ((commonContext L L).get j) :=
      (congrArg (fun xs : LCtx (Ty κ) => xs[i]?) (commonContext_self L)).symm.trans h
    obtain ⟨_, eq⟩ := get_eq_of_at dst
    change eqToHom (congrArg M.obj eq.symm) ≫ labelInject M k (labelAt_get L k) =
      labelInject M k dst
    rw [labelInject_coord M k dst eq.symm, labelInject_coord M k (labelAt_get L k) rfl,
      eqToHom_refl, Category.id_comp]

private theorem appendLookup_local {n : Nat} (R : Fin n → Ty κ) (L : LCtx (Ty κ)) (i : Fin n) :
    At (List.ofFn R ++ L) i (R i) := by
  change (List.ofFn R ++ L)[i.val]? = some (R i)
  rw [List.getElem?_append_left (by simp)]
  simp

private theorem appendLookup_exit {n : Nat} (R : Fin n → Ty κ) {L : LCtx (Ty κ)}
    {i : Nat} {A : Ty κ} (h : At L i A) :
    At (List.ofFn R ++ L) (n + i) A := by
  change (List.ofFn R ++ L)[n + i]? = some A
  rw [List.getElem?_append_right]
  · simpa using h
  · simp

private theorem labelMaps_split {n : Nat} (R S : Fin n → Ty κ) {L K : LCtx (Ty κ)}
    (len : L.length = K.length) :
    let P := fun i => commonType (R i) (S i)
    let h := commonContext_labels R S L K
    let l : (List.ofFn R ++ L).length = (List.ofFn S ++ K).length := by simp [len]
    (eqToHom (congrArg (labelObj M) h.symm) ≫ (labelMaps M l).1 ≫
        labelAppendSplit M (List.ofFn R) L =
      labelAppendSplit M (List.ofFn P) (commonContext L K) ≫
        coprod.map (labelMaps M len).1 (mapSlotLabels M (fun i => leftTy M (R i) (S i)))) ∧
    (eqToHom (congrArg (labelObj M) h.symm) ≫ (labelMaps M l).2 ≫
        labelAppendSplit M (List.ofFn S) K =
      labelAppendSplit M (List.ofFn P) (commonContext L K) ≫
        coprod.map (labelMaps M len).2 (mapSlotLabels M (fun i => rightTy M (R i) (S i)))) := by
  dsimp only
  let P := fun i => commonType (R i) (S i)
  have appended : (List.ofFn R ++ L).length = (List.ofFn S ++ K).length := by simp [len]
  constructor
  all_goals
    apply labelHom_ext M
    intro i A hi
    by_cases lt : i < n
    · let j : Fin n := ⟨i, lt⟩
      have ht := appendLookup_local P (commonContext L K) j
      have eq : A = P j := Option.some.inj (hi.symm.trans ht)
      subst A
      have hl := appendLookup_local R L j
      have hr := appendLookup_local S K j
      have cm := labelMaps_inject M appended hl hr
      have cut := labelAppendSplit_local M P (commonContext L K) j ht (by simp [At])
      rw [← Category.assoc (labelInject M i hi), labelInject_change M (commonContext_labels R S L K).symm]
      erw [reassoc_of% cut, coprod.inr_map]
      first
      | erw [reassoc_of% cm.1, labelAppendSplit_local M R L j hl (by simp [At]),
          reassoc_of% (mapSlotLabels_inject M _ j (by simp [At]) (by simp [At]))]
      | erw [reassoc_of% cm.2, labelAppendSplit_local M S K j hr (by simp [At]),
          reassoc_of% (mapSlotLabels_inject M _ j (by simp [At]) (by simp [At]))]
    · obtain ⟨j, rfl⟩ : ∃ j, i = n + j := ⟨i - n, by omega⟩
      have h := hi
      change (List.ofFn P ++ commonContext L K)[n + j]? = some A at h
      rw [List.getElem?_append_right (by simp)] at h
      have hc : At (commonContext L K) j A := by simpa using h
      have hc' := hc
      change (List.zipWith commonType L K)[j]? = some A at hc'
      rw [List.getElem?_zipWith] at hc'
      cases h₁ : L[j]? with
      | none => simp [h₁] at hc'
      | some U =>
        cases h₂ : K[j]? with
        | none => simp [h₁, h₂] at hc'
        | some W =>
          have eq : commonType U W = A := by simpa [h₁, h₂] using hc'
          subst A
          have hl := appendLookup_exit R h₁
          have hr := appendLookup_exit S h₂
          have cm := labelMaps_inject M appended hl hr
          have exits := labelMaps_inject M len h₁ h₂
          rw [← Category.assoc (labelInject M (n + j) hi), labelInject_change M (commonContext_labels R S L K).symm]
          rw [reassoc_of% (labelAppendSplit_exit M P (commonContext L K) hc hi), coprod.inl_map]
          first
          | erw [reassoc_of% cm.1, labelAppendSplit_exit M R L h₁ hl, reassoc_of% exits.1]
          | erw [reassoc_of% cm.2, labelAppendSplit_exit M S K h₂ hr, reassoc_of% exits.2]

end Labels

section Regions

variable {C : Type u₂} [Category.{v₂} C] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C]
  (J : V ⥤ C) [StrongElgotFreydCategory J]
  {Φ : Type v} [HasTy Φ (Ty κ)] [InstructionModel J M Φ]

private def ComparesRegion (r : Region Φ) : Prop :=
  ∀ {Γ Δ : VCtx (Ty κ)} {L K : LCtx (Ty κ)}
    (envLen : Γ.length = Δ.length) (labelLen : L.length = K.length)
    {hl : r.HasType Γ L} {hr : r.HasType Δ K}
    {f : J.obj (ctxObj M Γ) ⟶ J.obj (labelObj M L)}
    {g : J.obj (ctxObj M Δ) ⟶ J.obj (labelObj M K)},
    RegionDenotes J M hl f → RegionDenotes J M hr g →
    ∃ (hc : r.HasType (commonContext Γ Δ) (commonContext L K))
      (m : J.obj (ctxObj M (commonContext Γ Δ)) ⟶ J.obj (labelObj M (commonContext L K))),
      RegionDenotes J M hc m ∧
      m ≫ J.map (labelMaps M labelLen).1 = J.map (envMaps M Γ Δ envLen).1 ≫ f ∧
      m ≫ J.map (labelMaps M labelLen).2 = J.map (envMaps M Γ Δ envLen).2 ≫ g

private theorem compares_unique {Γ : VCtx (Ty κ)} {L : LCtx (Ty κ)} {r : Region Φ}
    (comparison : ComparesRegion M J r) {hl hr : r.HasType Γ L}
    {f g : J.obj (ctxObj M Γ) ⟶ J.obj (labelObj M L)}
    (d : RegionDenotes J M hl f) (e : RegionDenotes J M hr g) : f = g := by
  obtain ⟨_, _, _, hl, hr⟩ := comparison rfl rfl d e
  rw [labelMaps_diagonal, envMaps_diagonal] at hl hr
  have cancel := hl.symm.trans hr
  exact (cancel_epi (J.map (eqToHom (congrArg (ctxObj M) (commonContext_self Γ))))).mp cancel

private theorem compares_chosen {Γ Δ : VCtx (Ty κ)} {L K : LCtx (Ty κ)} {r : Region Φ}
    (comparison : ComparesRegion M J r) (el : Γ.length = Δ.length) (ll : L.length = K.length)
    {hl : r.HasType Γ L} {hr : r.HasType Δ K}
    {hc : r.HasType (commonContext Γ Δ) (commonContext L K)}
    {f : J.obj (ctxObj M Γ) ⟶ J.obj (labelObj M L)}
    {g : J.obj (ctxObj M Δ) ⟶ J.obj (labelObj M K)}
    {m : J.obj (ctxObj M (commonContext Γ Δ)) ⟶ J.obj (labelObj M (commonContext L K))}
    (d : RegionDenotes J M hl f) (e : RegionDenotes J M hr g) (c : RegionDenotes J M hc m) :
    m ≫ J.map (labelMaps M ll).1 = J.map (envMaps M Γ Δ el).1 ≫ f ∧
    m ≫ J.map (labelMaps M ll).2 = J.map (envMaps M Γ Δ el).2 ≫ g := by
  obtain ⟨_, m', dc, ha, hb⟩ := comparison el ll d e
  rw [compares_unique M J comparison c dc]
  exact ⟨ha, hb⟩

private theorem cast_exits {Γ : VCtx (Ty κ)} {L K : LCtx (Ty κ)} {r : Region Φ}
    (eq : L = K) {ht : r.HasType Γ L} {f : J.obj (ctxObj M Γ) ⟶ J.obj (labelObj M L)}
    (d : RegionDenotes J M ht f) :
    RegionDenotes J M (eq ▸ ht) (f ≫ J.map (eqToHom (congrArg (labelObj M) eq))) := by
  subst K
  simpa using d

private theorem compares_appended {Γ Δ : VCtx (Ty κ)} {L K : LCtx (Ty κ)} {r : Region Φ}
    (comparison : ComparesRegion M J r) (el : Γ.length = Δ.length) (ll : L.length = K.length)
    {n : Nat} (R S : Fin n → Ty κ)
    {hl : r.HasType Γ (List.ofFn R ++ L)} {hr : r.HasType Δ (List.ofFn S ++ K)}
    {f : J.obj (ctxObj M Γ) ⟶ J.obj (labelObj M (List.ofFn R ++ L))}
    {g : J.obj (ctxObj M Δ) ⟶ J.obj (labelObj M (List.ofFn S ++ K))}
    (d : RegionDenotes J M hl f) (e : RegionDenotes J M hr g) :
    let P := fun i => commonType (R i) (S i)
    ∀ {hc : r.HasType (commonContext Γ Δ) (List.ofFn P ++ commonContext L K)}
      {m : J.obj (ctxObj M (commonContext Γ Δ)) ⟶ J.obj (labelObj M (List.ofFn P ++ commonContext L K))},
    RegionDenotes J M hc m →
      (J.map (envMaps M Γ Δ el).1 ≫ f ≫ J.map (labelAppendSplit M (List.ofFn R) L) =
        m ≫ J.map (labelAppendSplit M (List.ofFn P) (commonContext L K)) ≫
          J.map (coprod.map (labelMaps M ll).1 (mapSlotLabels M (fun i => leftTy M (R i) (S i))))) ∧
      (J.map (envMaps M Γ Δ el).2 ≫ g ≫ J.map (labelAppendSplit M (List.ofFn S) K) =
        m ≫ J.map (labelAppendSplit M (List.ofFn P) (commonContext L K)) ≫
          J.map (coprod.map (labelMaps M ll).2 (mapSlotLabels M (fun i => rightTy M (R i) (S i))))) := by
  intro P hc m h
  -- Cast only the materialized label list. The split map then exposes the
  -- outward comparison and the componentwise map on the local state.
  have cast := cast_exits M J (commonContext_labels R S L K).symm h
  obtain ⟨sq₁, sq₂⟩ := compares_chosen M J comparison el (by simp [ll]) d e cast
  obtain ⟨split₁, split₂⟩ := labelMaps_split M R S ll
  constructor
  · have sq := congrArg (· ≫ J.map (labelAppendSplit M (List.ofFn R) L)) sq₁.symm
    simpa only [Category.assoc, ← J.map_comp_assoc, ← J.map_comp, split₁] using sq
  · have sq := congrArg (· ≫ J.map (labelAppendSplit M (List.ofFn S) K)) sq₂.symm
    simpa only [Category.assoc, ← J.map_comp_assoc, ← J.map_comp, split₂] using sq

private theorem compares_region {r : Region Φ} : ComparesRegion M J r := by
  induction r with
  | br i t =>
      intro Γ Δ L K el ll hl hr f g d e
      cases d with
      | br da =>
        cases e with
        | br ea =>
          rename_i A _ _ h B _ _ k
          obtain ⟨_, _, dm, hm₁, hm₂⟩ := term_common M J el da ea
          obtain ⟨inj₁, inj₂⟩ := labelMaps_inject M ll h k
          exact ⟨_, _, .br dm, post_square J hm₁ inj₁, post_square J hm₂ inj₂⟩
  | let₁ t r ih =>
      intro Γ Δ L K el ll hl hr f g d e
      cases d with
      | let₁ da db =>
        cases e with
        | let₁ ea eb =>
          obtain ⟨_, _, ma, hla, hra⟩ := term_common M J el da ea
          obtain ⟨_, _, mb, hlb, hrb⟩ := ih (by simp [el]) ll db eb
          exact ⟨_, _, .let₁ ma mb, bind_square J _ _ _ hla hlb, bind_square J _ _ _ hra hrb⟩
  | let₂ t r ih =>
      intro Γ Δ L K el ll hl hr f g d e
      cases d with
      | let₂ da db =>
        cases e with
        | let₂ ea eb =>
          obtain ⟨_, _, ma, hla, hra⟩ := term_common M J el da ea
          obtain ⟨_, _, mb, hlb, hrb⟩ := ih (by simp [el]) ll db eb
          refine ⟨_, _, .let₂ ma mb, ?_, ?_⟩
          · apply unpack_bind_square M J _ _ _ _ _ hla hlb
            simp [leftTy, typeMaps]
          · apply unpack_bind_square M J _ _ _ _ _ hra hrb
            simp [rightTy, typeMaps]
  | case a l r ihl ihr =>
      intro Γ Δ L K el ll hl hr f g d e
      cases d with
      | case da dl dr =>
        cases e with
        | case ea el' er' =>
          obtain ⟨_, _, ma, hla, hra⟩ := term_common M J el da ea
          obtain ⟨_, _, ml, hll, hrl⟩ := ihl (by simp [el]) ll dl el'
          obtain ⟨_, _, mr, hlr, hrr⟩ := ihr (by simp [el]) ll dr er'
          refine ⟨_, _, .case ma ml mr, ?_, ?_⟩
          · apply case_square J _ _ _ _ (post_square J hla ?_) hll hlr
            simp [leftTy, typeMaps]
          · apply case_square J _ _ _ _ (post_square J hra ?_) hrl hrr
            simp [rightTy, typeMaps]
  | cfg entry n rows ihe ihr =>
      intro Γ Δ L K el ll hl hr f g d e
      cases n with
      | zero =>
        cases d with
        | cfgZero _ _ de =>
          cases e with
          | cfgZero _ _ ee =>
            obtain ⟨hc, m, dm, eq₁, eq₂⟩ := ihe el ll de ee
            exact ⟨_, m, .cfgZero (R := Fin.elim0) hc (fun i => Fin.elim0 i) dm, eq₁, eq₂⟩
      | succ n =>
        obtain ⟨R, dl⟩ := d.cfg_readback J M
        obtain ⟨S, er⟩ := e.cfg_readback J M
        let P := fun i => commonType (R i) (S i)
        have dlData := dl
        have erData := er
        obtain ⟨hel, hbl, _, _, _, del, dbl, _, _⟩ := dlData
        obtain ⟨her, hbr, _, _, _, der, dbr, _, _⟩ := erData
        let labels := commonContext_labels R S L K
        have hc : entry.HasType (commonContext Γ Δ) (List.ofFn P ++ commonContext L K) :=
          labels ▸ hel.common her
        have bc (i) : (rows i).HasType (P i :: commonContext Γ Δ) (List.ofFn P ++ commonContext L K) :=
          labels ▸ (hbl i).common (hbr i)
        -- Use a genuine graph at the common family. Each smaller comparison
        -- gives functionality there, so both squares use this same graph.
        obtain ⟨m, mid⟩ := CfgDenotesAt.exists_of_typing J M P hc bc
        refine ⟨Region.HasType.cfg P hc bc, m, mid.denotes J M, ?_, ?_⟩
        · refine CfgDenotesAt.map_of_slot_squares J M (envMaps M Γ Δ el).1
            (fun i => leftTy M (R i) (S i)) (labelMaps M ll).1 ?_ ?_ mid dl
          · intro _ _ _ _ cm w
            exact (compares_appended M J ihe el ll R S w der cm).1
          · intro i _ _ _ _ cm w
            exact (compares_appended M J (ihr i) (by simp [el]) ll R S w (dbr i) cm).1
        · refine CfgDenotesAt.map_of_slot_squares J M (envMaps M Γ Δ el).2
            (fun i => rightTy M (R i) (S i)) (labelMaps M ll).2 ?_ ?_ mid er
          · intro _ _ _ _ cm w
            exact (compares_appended M J ihe el ll R S del w cm).2
          · intro i _ _ _ _ cm w
            exact (compares_appended M J (ihr i) (by simp [el]) ll R S (dbl i) w cm).2

theorem regionCoherent : RegionTypingCoherent (Φ := Φ) J M :=
  ⟨fun d e => compares_unique M J (compares_region M J) d e⟩

end Regions

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Categorical.FreeCodes
