module

public import Silmaril.Formats.Parser.CST.Defs
public import Mathlib.CategoryTheory.EqToHom

public section

namespace Silmaril.Proofs.Formats.Parser.CST

open Silmaril.Formats.Parser
open CategoryTheory

universe u

theorem toCarrierIdSub_comp_ofCarrierIdSub (S : Type u) :
    ParseCSTOver.toCarrierIdSub S ⋙ ParseCSTOver.ofCarrierIdSub S = 𝟭 _ := rfl

theorem ofCarrierIdSub_comp_toCarrierIdSub (S : Type u) :
    ParseCSTOver.ofCarrierIdSub S ⋙ ParseCSTOver.toCarrierIdSub S = 𝟭 _ := by
  refine Functor.ext (fun _ => rfl) ?_
  intro X Y f
  apply WideSubcategory.hom_ext
  apply InducedCategory.hom_ext
  apply ParseCSTTotal.hom_ext
  · exact (f.property : f.hom.hom.src = id).symm
  · rfl
  · rfl

theorem toAstIdSub_comp_ofAstIdSub (S A : Type u) :
    ParseCST.toAstIdSub S A ⋙ ParseCST.ofAstIdSub S A = 𝟭 _ := rfl

theorem ofAstIdSub_comp_toAstIdSub (S A : Type u) :
    ParseCST.ofAstIdSub S A ⋙ ParseCST.toAstIdSub S A = 𝟭 _ := by
  refine Functor.ext (fun _ => rfl) ?_
  intro X Y f
  apply WideSubcategory.hom_ext
  apply InducedCategory.hom_ext
  apply ParseCSTOver.hom_ext
  · exact (f.property : f.hom.hom.ast = id).symm
  · rfl

theorem exists_toTotalObj {S : Type u} (X : ParseCSTTotal.{u}) (h : X.Src = S) :
    ∃ Y : ParseCSTOver S, ParseCSTOver.toTotalObj Y = X := by
  obtain ⟨Src, AST, cst⟩ := X
  subst h
  exact ⟨⟨AST, cst⟩, rfl⟩

theorem toTotalObj_injective (S : Type u) :
    Function.Injective (ParseCSTOver.toTotalObj (S := S)) := by
  rintro ⟨A, X⟩ ⟨A', X'⟩ h
  simp only [ParseCSTOver.toTotalObj, ParseCSTTotal.mk.injEq, true_and] at h
  obtain ⟨rfl, h⟩ := h
  cases h
  rfl

theorem toOverObj_injective (S A : Type u) :
    Function.Injective (ParseCST.toOverObj (S := S) (A := A)) := by
  intro X X' h
  simp only [ParseCST.toOverObj, ParseCSTOver.mk.injEq, heq_eq_eq, true_and] at h
  exact h

theorem exists_toTotal_map {S : Type u} {X Y : ParseCSTOver S}
    (f : ParseCSTOver.toTotalObj X ⟶ ParseCSTOver.toTotalObj Y) (h : f.src = id) :
    ∃ g : X ⟶ Y, (ParseCSTOver.toTotal S).map g = f := by
  obtain ⟨src, ast, cst, hy, ha⟩ := f
  change src = id at h
  subst h
  exact ⟨⟨ast, cst, hy, ha⟩, rfl⟩

theorem exists_toOver_map {S A : Type u} {X Y : ParseCST S A}
    (f : ParseCST.toOverObj X ⟶ ParseCST.toOverObj Y) (h : f.ast = id) :
    ∃ g : X ⟶ Y, (ParseCST.toOver S A).map g = f := by
  obtain ⟨ast, cst, hy, ha⟩ := f
  change ast = id at h
  subst h
  exact ⟨⟨cst, hy, ha⟩, rfl⟩

end Silmaril.Proofs.Formats.Parser.CST
