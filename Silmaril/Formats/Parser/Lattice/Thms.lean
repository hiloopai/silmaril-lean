module

public import Silmaril.Formats.Parser.Lattice.Defs
public import Silmaril.Formats.Parser.Thms
public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Equivalence

public section

/-!
# What the fixed-level lattice gives categorically

Statements about `Silmaril.Formats.Parser.FixedAST`: it is thin, its products
and coproducts are meets and joins (Mathlib's
`CategoryTheory.Limits.CompleteLattice`), carrier pullback is a left adjoint
and so preserves colimits, and the existing byte-level `FixedObj` category is
equivalent to `FixedAST Bytes A`.  Pullback does not preserve products in
general (`ParseAST.pull_inf_counterexample` and `pull_prod_counterexample`).
-/

namespace Silmaril.Formats.Parser

open CategoryTheory CategoryTheory.Limits
open Silmaril.Formats.Tokenization

universe w w' u u' v v'

namespace FixedAST

variable {S : Type u} {S' : Type u'} {A : Type v} {B : Type v'}

/-! ## Thin category of inclusions -/

theorem nonempty_hom_iff (X Y : FixedAST S A) : Nonempty (X ⟶ Y) ↔ X ≤ Y :=
  ⟨fun ⟨f⟩ => leOfHom f, fun h => ⟨homOfLE h⟩⟩

theorem le_iff (X Y : FixedAST S A) : X ≤ Y ↔ ∀ s a, X.rel s a → Y.rel s a := Iff.rfl

instance (X Y : FixedAST S A) : Subsingleton (X ⟶ Y) := inferInstance

example : Quiver.IsThin (FixedAST S A) := inferInstance

/-! ## Products are meets, coproducts are joins -/

example : HasLimits (FixedAST S A) := inferInstance
example : HasColimits (FixedAST S A) := inferInstance

theorem prod_eq_inf (X Y : FixedAST S A) : Limits.prod X Y = X ⊓ Y :=
  CompleteLattice.prod_eq_inf X Y

theorem coprod_eq_sup (X Y : FixedAST S A) : Limits.coprod X Y = X ⊔ Y :=
  CompleteLattice.coprod_eq_sup X Y

theorem limit_eq_iInf {J : Type w} [Category.{w'} J] (F : J ⥤ FixedAST S A) :
    limit F = iInf F.obj :=
  CompleteLattice.limit_eq_iInf F

theorem colimit_eq_iSup {J : Type w} [Category.{w'} J] (F : J ⥤ FixedAST S A) :
    colimit F = iSup F.obj :=
  CompleteLattice.colimit_eq_iSup F

theorem prod_apply (X Y : FixedAST S A) (s : S) (a : A) :
    (Limits.prod X Y).rel s a ↔ X.rel s a ∧ Y.rel s a := by
  rw [prod_eq_inf]; exact Iff.rfl

theorem coprod_apply (X Y : FixedAST S A) (s : S) (a : A) :
    (Limits.coprod X Y).rel s a ↔ X.rel s a ∨ Y.rel s a := by
  rw [coprod_eq_sup]; exact Iff.rfl

/-! ## Reindexing functors -/

@[simp] theorem mapFunctor_obj (f : A → B) (X : FixedAST S A) :
    (mapFunctor f).obj X = map f X := rfl

@[simp] theorem comapFunctor_obj (f : A → B) (X : FixedAST S B) :
    (comapFunctor f).obj X = comap f X := rfl

@[simp] theorem pullFunctor_obj (P : ParseAST S' S) (X : FixedAST S A) :
    (pullFunctor P).obj X = pull P X := rfl

/-- Carrier pullback is a left adjoint, so it preserves all colimits (joins). -/
theorem pullFunctor_preservesColimits (P : ParseAST S' S) :
    PreservesColimitsOfSize.{w, w'} (pullFunctor (A := A) P) :=
  (pullAdj P).leftAdjoint_preservesColimits

/-- Preimage along an AST map is a right adjoint, so it preserves all limits (meets). -/
theorem comapFunctor_preservesLimits (f : A → B) :
    PreservesLimitsOfSize.{w, w'} (comapFunctor (S := S) f) :=
  (mapComapAdj f).rightAdjoint_preservesLimits

/-- Carrier pullback does not preserve binary products in general. -/
theorem pull_prod_counterexample :
    ∃ (P : ParseAST Unit Bool) (X Y : FixedAST Bool Unit),
      pull P (Limits.prod X Y) ≠ Limits.prod (pull P X) (pull P Y) := by
  obtain ⟨P, R, T, h⟩ := ParseAST.pull_inf_counterexample
  exact ⟨P, of R, of T, by rw [prod_eq_inf, prod_eq_inf]; exact h⟩

/-! ## Functoriality in the indices -/

theorem astReindex_map_apply (S : Type u) {A B : Type v} (f : A ⟶ B) (X : FixedAST S A) :
    (astReindex S).map f X = map f X := rfl

theorem carrierReindex_map_apply (A : Type v) {X Y : RelCarrier.{u}} (P : X ⟶ Y)
    (R : FixedAST Y.carrier A) : (carrierReindex A).map P.op R = pull P R := rfl

/-- Along graphs of functions, carrier reindexing is precomposition. -/
theorem carrierReindex_graph (A : Type v) {S S' : Type u} (g : S' ⟶ S) (R : FixedAST S A) :
    (carrierReindex A).map (RelCarrier.graphFunctor.map g).op R = ParseAST.precomp g R :=
  ParseAST.pull_graph _ R

/-! ## The existing byte-level fixed category -/

instance fixedObj_hom_subsingleton {A : Type u} (R T : FixedObj A) : Subsingleton (R ⟶ T) :=
  inferInstanceAs (Subsingleton (FixedHom R T))

/-- The existing `FixedObj` category, onto the byte-carrier fixed level. -/
def ofFixedObj (A : Type u) : FixedObj A ⥤ FixedAST Bytes A where
  obj R := of R
  map f := homOfLE fun _ _ h => fixed_hom_le f h

/-- The byte-carrier fixed level, onto the existing `FixedObj` category. -/
def toFixedObj (A : Type u) : FixedAST Bytes A ⥤ FixedObj A where
  obj X := X.rel
  map f := fixed_hom_of_le fun b a h => leOfHom f b a h
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The existing `FixedObj A` category is equivalent to `FixedAST Bytes A`. -/
def fixedObjEquiv (A : Type u) : FixedObj A ≌ FixedAST Bytes A where
  functor := ofFixedObj A
  inverse := toFixedObj A
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => Subsingleton.elim _ _)
  functor_unitIso_comp _ := Subsingleton.elim _ _

end FixedAST

namespace RelCarrier

theorem comp_eq {X Y Z : RelCarrier.{u}} (P : X ⟶ Y) (Q : Y ⟶ Z) :
    P ≫ Q = ParseAST.comp P Q := rfl

theorem id_eq (X : RelCarrier.{u}) : 𝟙 X = (ParseAST.ident : ParseAST X.carrier X.carrier) := rfl

/-- Distinct functions have distinct graphs. -/
instance graphFunctor_faithful : graphFunctor.{u}.Faithful where
  map_injective {S T} f g h := by
    ext x
    exact (congrFun (congrFun h x) (g x)).mpr rfl

end RelCarrier

end Silmaril.Formats.Parser
