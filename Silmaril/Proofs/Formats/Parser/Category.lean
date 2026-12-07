module

public import Silmaril.Formats.Parser.Category.Defs
public import Silmaril.Formats.Parser.Defs

public section

namespace Silmaril.Proofs.Formats.Parser.Category

open CategoryTheory
open Silmaril.Formats.Parser
open Silmaril.Formats.Parser.ParseAST

universe u v

theorem cartesian_lift {S S' : Type u} {A : Type v} (σ : S → S') (T : ParseAST S' A)
    {Z : Obj.{u, v}} (h : Z ⟶ ⟨S', A, T⟩) (k : Z.S → S) (hk : σ ∘ k = h.carrier) :
    ∃! l : Z ⟶ ⟨S, A, precomp σ T⟩, l.carrier = k ∧ l ≫ cartesian σ T = h := by
  refine ⟨⟨k, h.ast, fun s a hz => ?_⟩, ⟨rfl, ?_⟩, ?_⟩
  · change T (σ (k s)) (h.ast a)
    rw [← Function.comp_apply (f := σ), hk]
    exact h.sound hz
  · exact Hom.ext hk rfl
  · rintro l ⟨hl, hc⟩
    have ha : (l ≫ cartesian σ T).ast = h.ast := congrArg Hom.ast hc
    exact Hom.ext hl ha

theorem carrierObj_incl_not_full : ¬ (CarrierObj.incl.{0, 0} Bool).Full := by
  intro hfull
  let X : CarrierObj.{0, 0} Bool := ⟨Unit, ⊤⟩
  let g : (CarrierObj.incl Bool).obj X ⟶ (CarrierObj.incl Bool).obj X :=
    (⟨not, id, fun _ _ _ => trivial⟩ : Hom _ _)
  obtain ⟨f, hf⟩ := hfull.map_surjective g
  have := congrFun (congrArg Hom.carrier hf) true
  exact Bool.noConfusion this

theorem fixedAST_incl_not_full : ¬ (FixedAST.incl.{0, 0} Unit Bool).Full := by
  intro hfull
  let X : FixedAST Unit Bool := ⊤
  let g : (FixedAST.incl Unit Bool).obj X ⟶ (FixedAST.incl Unit Bool).obj X :=
    (⟨not, fun _ _ _ => trivial⟩ : CarrierObj.Hom _ _)
  obtain ⟨f, hf⟩ := hfull.map_surjective g
  have := congrFun (congrArg CarrierObj.Hom.ast hf) true
  exact Bool.noConfusion this

theorem toCarrierObj_comp_toIdCarrier (S : Type u) :
    IdCarrier.toCarrierObj.{u, v} S ⋙ CarrierObj.toIdCarrier S = 𝟭 _ := by
  refine Functor.ext (fun _ => rfl) fun X Y f => ?_
  exact Subtype.ext (Hom.ext f.2.symm rfl)

end Silmaril.Proofs.Formats.Parser.Category
