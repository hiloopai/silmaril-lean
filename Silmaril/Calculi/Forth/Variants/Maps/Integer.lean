module

public import Silmaril.Calculi.Forth.Variants.Maps.Profiles
public import Silmaril.Calculi.Forth.Institution.Languages.Thms
import Silmaril.Proofs.Calculi.Forth.Variants.Maps.Literals

/-! # Integer and fixed-width models of the Forth institution -/

@[expose] public section

namespace Silmaril.Calculi.Forth.Variants

open Institution Silmaril.Logic.Institution.Observational

def integerModel (p : Concrete.Program) := Model.concrete Presentation.sig (integer p)

namespace Signed

variable (w : Nat) (p : Concrete.Program)

def modularModel := Model.concrete Presentation.sig (source w p)

/-- Public integer literals interpreted in the machine alphabet. -/
def model : Model (source w p).sig Presentation.sig :=
  (modularModel w p).retarget (target w p) (reduction w p).map

theorem behavior (ws : List (source w p).sig.Word) :
    (model w p).behavior legacy ws =
      encode (reduction w p).map '' (modularModel w p).behavior legacy ws :=
  Model.behavior_retarget (modularModel w p) (reduction w p)
    (fun x => ⟨x.toInt, BitVec.ofInt_toInt⟩) ws

/-- Equations and refinements descend. The residue map need not be injective. -/
theorem satisfies (φ : Institution.Sentence (source w p).sig)
    (h : (modularModel w p).Sat legacy φ) : (model w p).Sat legacy φ := by
  cases φ <;> simp only [Model.Sat, Sentence.Holds, behavior] at *
  · rw [h]
  · exact Set.image_mono h

/-- Reflection holds after quotienting the source observations on both input and output. -/
theorem sat_iff_image (φ : Institution.Sentence (source w p).sig) :
    (model w p).Sat legacy φ ↔
      Sentence.Holds (fun ws => encode (reduction w p).map ''
        (modularModel w p).behavior legacy ws) φ := by
  cases φ <;> simp only [Model.Sat, Sentence.Holds, behavior] <;> rfl

theorem literal_eq_iff (x y : Int) :
    (model w p).Sat legacy (.eq [.lit x] [.lit y]) ↔ BitVec.ofInt w x = BitVec.ofInt w y :=
  Maps.Proofs.literals (model w p) x y

theorem modular_literal_eq_iff (x y : Int) :
    (modularModel w p).Sat legacy (.eq [.lit x] [.lit y]) ↔ x = y :=
  Maps.Proofs.literals (modularModel w p) x y

end Signed
end Silmaril.Calculi.Forth.Variants
