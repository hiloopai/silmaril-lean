module

public import Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Relational.Return

/-! # Reflection of the LetCase tests by the singleton jump -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.Regions.SingleExit

open Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions
open Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.SingleExit
open Silmaril.Isotope Semantics
open Isotope.Institution (InstrSig)
open Isotope.Institution.Relational (Model)

universe v

variable {τ ε : Type} [TypeFormers τ] {P : InstrSig τ ε}

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

theorem structural_sat (M : Structural.Model P) (e : Isotope.Institution.Relational.LetCase.Sentence P Γ₀) :
    (Structural.binary.obj P).Sat M (sentence e) ↔ ((Isotope.Institution.LetCase.inst Γ₀).obj P).Sat M e := by
  change Structural.observe M (ret e.2.1) = Structural.observe M (ret e.2.2) ↔ _
  rw [observe_ret M e.2.1, observe_ret M e.2.2]
  exact ⟨fun h => eq_of_heq (Structural.Tree.br.inj h).2, fun h => congrArg (Structural.Tree.br _) h⟩

variable {D : τ → Type v} [ProductModel D] [UnitModel D] [CoproductModel D]

theorem relational_sat (M : Model D P) (e : Isotope.Institution.Relational.LetCase.Sentence P Γ₀) :
    ((Relational.binary D).obj P).Sat M (sentence e) ↔
      Isotope.Institution.Relational.LetCase.Sentence.Satisfies M e := by
  change Relational.returns M (ret e.2.1) = Relational.returns M (ret e.2.2) ↔ _
  rw [returns_ret M e.2.1, returns_ret M e.2.2, (Relational.jump_injective _).eq_iff]
  constructor
  · intro h γ ρ y
    have he : γ = (fun v => nomatch v) := funext fun v => nomatch v
    subst γ
    exact iff_of_eq (congrFun (congrFun h ρ) y)
  · exact fun h => funext fun ρ => funext fun y => propext (h _ ρ y)

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.Regions.SingleExit
