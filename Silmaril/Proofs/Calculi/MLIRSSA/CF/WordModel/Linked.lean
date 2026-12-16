module

public import Silmaril.Calculi.MLIRSSA.CF.WordModel.Defs

public section

namespace Silmaril.Proofs.MLIRSSA.CF

open Silmaril.MLIRSSA.CF
open MLIR.Pure (OpSignature Eval)
open MLIR.Arith (Width)
open CategoryTheory SSA.CalculusInstitution

variable {O : OpSignature} {D E : List (List Width)} {I R : List Width}

theorem model_ofModel (M : Model O) : (Packed.ofModel M).model = M := by
  cases M
  apply congrArg Model.mk
  funext A w p x
  exact congrArg _ (fields_payload x)

theorem ofModel_model (M : Packed O) : Packed.ofModel M.model = M := by
  cases M
  apply congrArg Packed.mk
  funext A w p x
  exact congrArg _ (payload_fields A x)

theorem lexical_agree (ev : Eval O) (g : Graph O D I R) (h : Graph O E I R) :
    (interp ev).interpL (lexical g).tr = (interp ev).interpL (lexical h).tr ↔
      returns ev g = returns ev h := by
  constructor
  · intro he
    funext x y
    rw [← lexical_iff, ← lexical_iff, he]
  · intro he
    apply funext
    rintro ⟨⟨⟩, xs⟩
    obtain ⟨x, rfl⟩ := (payloadEquiv I).surjective xs
    apply Set.ext
    rintro (e | ys)
    · exact e.elim
    · obtain ⟨y, rfl⟩ := (payloadEquiv R).surjective ys
      change resultTag ev y ∈ (interp ev).interpL (lexical g).tr (initial ev x) ↔
        resultTag ev y ∈ (interp ev).interpL (lexical h).tr (initial ev x)
      rw [lexical_iff, lexical_iff, he]

theorem lexical_sat (M : Model O) (s : Sentence Presentation.mlir.raw O) :
    (Freyd.lexical.categorical.room (vocab O)).Sat (relationalModel M) (lexicalSentence s) ↔
      (Presentation.mlir.semantics.room O).Sat ⟨M⟩ s := by
  let I := Freyd.restrict (sigMap s.link) (interp M.eval)
  let ev : Eval s.source := (M.reduct s.link).eval
  change I.interpL (lexical s.equation.lhs.2).tr = I.interpL (lexical s.equation.rhs.2).tr ↔
    Presentation.encoded (a := s.equation.judgment) ev (returns ev s.equation.lhs.2) =
      Presentation.encoded (a := s.equation.judgment) ev (returns ev s.equation.rhs.2)
  rw [show I = interp ev from restrict_interp s.link M.eval, lexical_agree]
  exact (Presentation.encoded_injective ev).eq_iff.symm

theorem ordinary_sat (M : Model O) (s : Sentence Presentation.mlir.raw O) :
    (Freyd.program.categorical.room (vocab O)).Sat (relationalModel M) (ordinarySentence s) ↔
      (Presentation.mlir.semantics.room O).Sat ⟨M⟩ s := by
  let I := Freyd.restrict (sigMap s.link) (interp M.eval)
  rw [← lexical_sat]
  exact iff_of_eq (congrArg₂ Eq (I.sound_lab (ordinary_eqv s.equation.lhs.2))
    (I.sound_lab (ordinary_eqv s.equation.rhs.2)))

end Silmaril.Proofs.MLIRSSA.CF
