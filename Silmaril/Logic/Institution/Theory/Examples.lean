module

import Silmaril.Logic.Institution.Examples.Equational
import Silmaril.Logic.Institution.Examples.Propositional
import Silmaril.Logic.Institution.Theory.Thms
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Products

/-! Binary theory (co)products in classical propositional and many-sorted equational logic. -/

namespace Silmaril.Logic.Institution.Theory.Examples

open CategoryTheory Limits Institution.Examples Institution.Examples.PL

noncomputable section

section FixedSignature

private def positive : Fiber PL.institution Bool := Fiber.ofAxioms {.var true}
private def negative : Fiber PL.institution Bool := Fiber.ofAxioms {.imp (.var true) .bot}

example : IsLimit (Fiber.productFan positive negative) := Fiber.productFanIsLimit _ _
example : IsColimit (Fiber.coproductCofan positive negative) := Fiber.coproductCofanIsColimit _ _

-- The false valuation is a model of the negative theory.
example : Formula.var true ∉ (Fiber.productFan positive negative).pt.val := by
  intro h
  have hneg := h.2
  change Formula.var true ∈ (PL.room Bool).closure {.imp (.var true) .bot} at hneg
  exact hneg (ULift.up fun _ => False) (by
    intro φ hφ
    have eq : φ = .imp (.var true) .bot := hφ
    subst φ
    exact id)

-- The closed union entails falsity.
example : Formula.bot ∈ (Fiber.coproductCofan positive negative).pt.val := by
  intro M hM
  have pos : Formula.var true ∈ positive.val := (PL.room Bool).subset_closure _ (Set.mem_singleton _)
  have neg : Formula.imp (.var true) .bot ∈ negative.val :=
    (PL.room Bool).subset_closure _ (Set.mem_singleton _)
  exact hM _ (Or.inr neg) (hM _ (Or.inl pos))

-- Identity legs give a fiber product of a theory with itself. In the total
-- category a cone can rename variables differently along its two legs.
example :
    ¬ Nonempty (IsLimit (BinaryFan.mk (𝟙 ((leastTheory PL.institution).obj Bool))
      (𝟙 ((leastTheory PL.institution).obj Bool)))) := by
  rintro ⟨h⟩
  let f := (leastTheory PL.institution).map (TypeCat.ofHom (fun _ : Unit => true))
  let g := (leastTheory PL.institution).map (TypeCat.ofHom (fun _ : Unit => false))
  have hf : BinaryFan.IsLimit.lift h f g = f := by
    simpa using BinaryFan.IsLimit.lift_fst h f g
  have hg : BinaryFan.IsLimit.lift h f g = g := by
    simpa using BinaryFan.IsLimit.lift_snd h f g
  have different : true = false := congrArg (fun k => k.hom.sig ()) (hf.symm.trans hg)
  cases different

end FixedSignature

section VaryingSignatures

private def source : Spec PL.institution := ⟨Unit, {.var ()}⟩
private def target : Spec PL.institution := ⟨Bool, {.var true}⟩

private def leftTheory := (Spec.closure PL.institution).obj source
private def rightTheory := (Spec.closure PL.institution).obj target

private def signatureProduct : BinaryFan leftTheory.sig rightTheory.sig :=
  Types.binaryProductCone Unit Bool

private def signatureCoproduct : BinaryCofan leftTheory.sig rightTheory.sig :=
  Types.binaryCoproductCocone Unit Bool

example : IsLimit (productFan signatureProduct) :=
  productFanIsLimit (Types.binaryProductLimit Unit Bool)

example : IsColimit (coproductCofan signatureCoproduct) :=
  coproductCofanIsColimit (Types.binaryCoproductColimit Unit Bool)

-- Its translations along the projections are respectively p ∨ p and q ∨ r.
example :
    Formula.or (.var ((), true)) (.var ((), false)) ∈
      (productFan signatureProduct).pt.sentences := by
  exact ⟨fun M hM => Or.inl (hM _ (Set.mem_singleton _)),
    fun M hM => Or.inl (hM _ (Set.mem_singleton _))⟩

-- The sum signature keeps the two atoms distinct and the coproduct entails their conjunction.
example :
    Formula.and (.var (Sum.inl ())) (.var (Sum.inr true)) ∈
      (coproductCofan signatureCoproduct).pt.sentences := by
  rw [coproduct_sentences]
  intro M hM
  exact ⟨hM _ (Or.inl ⟨.var (), (PL.room Unit).subset_closure _ (Set.mem_singleton _), rfl⟩),
    hM _ (Or.inr ⟨.var true, (PL.room Bool).subset_closure _ (Set.mem_singleton _), rfl⟩)⟩

-- The same colimit transports to semantic specifications by the existing equivalence.
example :
    IsColimit ((Theory.toSpec PL.institution).mapCocone (coproductCofan signatureCoproduct)) :=
  isColimitOfPreserves _ (coproductCofanIsColimit (Types.binaryCoproductColimit Unit Bool))

-- The theory institution uses the product projection to rename sentences and reduce models.
example (M : ((Theory.institution PL.institution).obj leftTheory).Mod) :
    ((Theory.institution PL.institution).obj leftTheory).Sat M (.var ()) ↔
      ((Theory.institution PL.institution).obj (productFan signatureProduct).pt).Sat
        (((Theory.institution PL.institution).map (productFan signatureProduct).fst).mod.obj M)
        (.var ((), true)) :=
  ((Theory.institution PL.institution).map (productFan signatureProduct).fst).sat M (.var ((), true))

end VaryingSignatures

section Equational

private def oneSort : EQ.Signature := ⟨Unit, fun _ _ _ => Empty⟩

private def variablesEqual (i j : Fin 3) : EQ.Equation oneSort :=
  ⟨3, fun _ => (), (), .var i, .var j⟩

private def firstEquality : Fiber EQ.institution oneSort :=
  Fiber.ofAxioms {variablesEqual 0 1}

private def secondEquality : Fiber EQ.institution oneSort :=
  Fiber.ofAxioms {variablesEqual 1 2}

example : IsColimit (Fiber.coproductCofan firstEquality secondEquality) :=
  Fiber.coproductCofanIsColimit _ _

-- In the closed union, x = y and y = z entail x = z.
example : variablesEqual 0 2 ∈ (Fiber.coproductCofan firstEquality secondEquality).pt.val := by
  intro M hM ρ
  have h₁ : variablesEqual 0 1 ∈ firstEquality.val :=
    (EQ.room oneSort).subset_closure _ (Set.mem_singleton _)
  have h₂ : variablesEqual 1 2 ∈ secondEquality.val :=
    (EQ.room oneSort).subset_closure _ (Set.mem_singleton _)
  exact (hM _ (Or.inl h₁) ρ).trans (hM _ (Or.inr h₂) ρ)

end Equational

end

end Silmaril.Logic.Institution.Theory.Examples
