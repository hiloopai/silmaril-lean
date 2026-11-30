module

public import Silmaril.Logic.Arithmetic.Buchi.Defs
public import Silmaril.Logic.Arithmetic.Soundness.Defs
public import Silmaril.Logic.ArithmeticToSecondOrder.Category
public import Silmaril.Logic.SecondOrderArithmetic.FullStandard

@[expose] public section

namespace Silmaril.Logic.Arithmetic.Institution

open Silmaril.Inst
open Silmaril.Logic.Institution (Room)
open Metatheory
open Silmaril.Logic.Institution.Examples

/-- A fixed signature and a single designated model, with satisfaction given by `holds`. -/
def standardPlain (Sen : Type) (holds : Sen → Prop) : Plain (Disc Unit) where
  Sen _ := Sen
  map _ := id
  map_id _ _ := rfl
  map_comp _ _ _ := rfl
  Mod _ := Unit
  reduct _ := id
  reduct_id _ _ := rfl
  reduct_comp _ _ _ := rfl
  Sat _ := holds
  sat_map _ _ _ := Iff.rfl

/-- Native scoped arithmetic with the standard interpretation of its operations on `ℕ`. -/
def natPlain : Plain (Disc Unit) := standardPlain Sentence Soundness.TrueInNat

abbrev natInst : Institution₀ := natPlain.toInst
abbrev signature : Disc Unit := ()
abbrev natRoom : Room.{0, 0, 0} := natInst.room signature
abbrev natModel : natRoom.Mod := ()

/-- Closed formulas of the existing full second-order inference system. -/
abbrev SOASentence : Type := (ArithmeticToSecondOrder.closedInference .Z2Full).Conclusion

/-- Second-order arithmetic with numbers `ℕ` and all subsets of `ℕ`. -/
def fullStandardPlain : Plain (Disc Unit) := standardPlain SOASentence fun φ =>
  φ.val.henkinEval SecondOrderArithmetic.fullStandard SecondOrderArithmetic.fullStandard.env₀

abbrev fullStandardInst : Institution₀ := fullStandardPlain.toInst
abbrev fullStandardRoom : Room.{0, 0, 0} := fullStandardInst.room signature
abbrev fullStandardModel : fullStandardRoom.Mod := ()

/-- The designated arithmetic room uses the same proof fibers as the native calculus. -/
def inference (Ax : Soundness.AxiomFamily) : InferenceSystemCat where
  Conclusion := natRoom.Sen
  Derivation φ := Derivation Ax [] φ

/-- Satisfaction at a room model, regarded as a specification in the inference category. -/
def modelInference (R : Room.{0, 0, 0}) (M : R.Mod) : InferenceSystemCat where
  Conclusion := R.Sen
  Derivation φ := PLift (R.Sat M φ)

/-- Interpret the existing UFOL additive terms in the scoped arithmetic syntax. -/
def presburgerTerm {n : ℕ} : UFOL.Term Buchi.presburgerSignature n → Term n
  | .var i => .var i
  | .app .zero _ => .zero
  | .app .one _ => .succ .zero
  | .app .add args => .add (presburgerTerm (args 0)) (presburgerTerm (args 1))

/-- Interpret the existing UFOL additive formulas, preserving de Bruijn scopes. -/
def presburgerFormula : {n : ℕ} → UFOL.Formula Buchi.presburgerSignature n → Formula n
  | _, .eq s t => .equal (presburgerTerm s) (presburgerTerm t)
  | _, .rel r _ => nomatch r
  | _, .tt => .imp .bot .bot
  | _, .not p => (presburgerFormula p).neg
  | _, .and p q => .conj (presburgerFormula p) (presburgerFormula q)
  | _, .all p => .all (presburgerFormula p)

/-- The proof compiler's sentence map, including its existing closedness certificate. -/
abbrev compileSentence : Sentence → SOASentence := ArithmeticToSecondOrder.paToSOAInference.map

/-- The full SOA proof trees produced by the PA compiler, with their source proofs retained. -/
inductive CompiledProof : SOASentence → Type where
  | ofPA {φ : Sentence} (d : PAProof [] φ) : CompiledProof (compileSentence φ)

/-- Forget the PA provenance and keep the actual SOA proof produced by the compiler. -/
def CompiledProof.toSOA {φ : SOASentence} (d : CompiledProof φ) :
    SecondOrderArithmetic.Proof .Z2Full φ.val :=
  match d with
  | .ofPA d => ArithmeticToSecondOrder.paToSOAInference.mapDerivation d

end Silmaril.Logic.Arithmetic.Institution
