module

public import Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Relational.Return
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.Regions.Relational.Return

/-! # The singleton jump as a satisfaction-preserving map of institutions -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.SingleExit

open CategoryTheory Silmaril.Logic.Institution Silmaril.Isotope Semantics
open Isotope.Institution (InstrSig)
open Isotope.Institution.Relational (Model)

universe v

variable {τ ε : Type} [TypeFormers τ] {P : InstrSig τ ε} {i : Theory.TypingIndex τ}
  {p q : Profile}

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-- Quote the singleton jump in any profile. Its operand keeps the source witness. -/
def quote (q : Profile) (a : Case.Side p Γ₀ P i) : Side q P (index i) :=
  (split q P _).quote (ret a.native)

theorem structural_sat (M : Structural.Model P) (e : Isotope.Institution.Relational.LetCase.Sentence P Γ₀) :
    (Structural.binary.obj P).Sat M (sentence e) ↔ ((Isotope.Institution.LetCase.inst Γ₀).obj P).Sat M e :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.Regions.SingleExit.structural_sat M e

def binaryStructural : Isotope.Institution.LetCase.inst (ε := ε) Γ₀ ⟶ Structural.binary where
  app _ := ⟨sentence, 𝟭 _, structural_sat⟩
  naturality _ _ g := Room.hom_ext (funext (sentence_map g)) rfl

def structural (p q : Profile) : Case.algebra (ε := ε) p Γ₀ ⟶ Structural.indexed q :=
  (Case.algebraIso p Γ₀).hom ≫ binaryStructural ≫ (Structural.iso q).inv

theorem structural_equate (a b : Case.Side p Γ₀ P i) :
    ((structural p q).app P).sen (Case.equate a b) = equate (quote q a) (quote q b) :=
  (equations q P).symm_apply_eq.mpr rfl

variable {D : τ → Type v} [ProductModel D] [UnitModel D] [CoproductModel D]

theorem relational_sat (M : Model D P) (e : Isotope.Institution.Relational.LetCase.Sentence P Γ₀) :
    ((Relational.binary D).obj P).Sat M (sentence e) ↔
      Isotope.Institution.Relational.LetCase.Sentence.Satisfies M e :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.Regions.SingleExit.relational_sat M e

variable (D)

def binaryRelational : Isotope.Institution.Relational.LetCase.institution (ε := ε) D Γ₀ ⟶ Relational.binary D where
  app _ := ⟨sentence, 𝟭 _, relational_sat⟩
  naturality _ _ g := Room.hom_ext (funext (sentence_map g)) rfl

def relational (p q : Profile) : Case.relational (ε := ε) p Γ₀ D ⟶ Relational.indexed D q :=
  (Case.relationalIso p Γ₀ D).hom ≫ binaryRelational D ≫ (Relational.iso D q).inv

theorem relational_equate (a b : Case.Side p Γ₀ P i) :
    ((relational D p q).app P).sen (Case.equate a b) = equate (quote q a) (quote q b) :=
  (equations q P).symm_apply_eq.mpr rfl

/-- Both translations retain the whole model category, including all homomorphisms or inclusions. -/
theorem structural_models (p q : Profile) (P : InstrSig τ ε) :
    ((structural p q).app P).mod = 𝟭 (Structural.Model P) := rfl

theorem relational_models (p q : Profile) (P : InstrSig τ ε) :
    ((relational D p q).app P).mod = 𝟭 (Model D P) := rfl

end Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.SingleExit
