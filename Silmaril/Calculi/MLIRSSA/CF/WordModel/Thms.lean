module

public import Silmaril.Calculi.MLIRSSA.CF.WordModel.Defs
import Silmaril.Proofs.Calculi.MLIRSSA.CF.WordModel.Linked

/-! Two-sided comparison over the word signature equivalence and validation in
the lexical and ordinary Freyd institutions of Neel Krishnaswami's calculi. -/

@[expose] public section

namespace Silmaril.MLIRSSA.CF

open MLIR.Pure (OpSignature Eval)
open MLIR.Arith (Width)
open CategoryTheory Opposite Logic.Institution
open SSA.CalculusInstitution SSA.IndexedProducts

variable {O P : OpSignature}

namespace Packed

theorem model_ofModel (M : Model O) : (ofModel M).model = M :=
  Proofs.MLIRSSA.CF.model_ofModel M

theorem ofModel_model (M : Packed O) : ofModel M.model = M :=
  Proofs.MLIRSSA.CF.ofModel_model M

theorem model_reduct (f : O ⟶ P) (M : Packed P) :
    (M.reduct f).model = M.model.reduct f := rfl

/-- Recover the primitive on every binary packet, including the empty input. -/
theorem interp_op (M : Packed O) {A : List Width} {w : Width} (p : O A w) (x : Payload A) :
    (interp M.model.eval).pop (.op p) x = M.op p x :=
  congrArg (M.op p) (payload_fields A x)

def iso (O : OpSignature) : Cat.of (Discrete (Packed O)) ≅ Cat.of (Discrete (Model O)) where
  hom := ⟨Discrete.functor (fun M => Discrete.mk M.model)⟩
  inv := ⟨Discrete.functor (fun M => Discrete.mk (ofModel M))⟩
  hom_inv_id := Cat.Hom.ext (CategoryTheory.Functor.ext (fun M => congrArg Discrete.mk (ofModel_model M.as)))
  inv_hom_id := Cat.Hom.ext (CategoryTheory.Functor.ext (fun M => congrArg Discrete.mk (model_ofModel M.as)))

def modelsIso : models ≅ CF.models :=
  NatIso.ofComponents (fun O => iso O.unop)
    (fun _ => Cat.Hom.ext (CategoryTheory.Functor.ext (fun _ => rfl)))

variable (p : Presentation)

def equationsIso : Presentation.mlir.normalizedSemantics.institution ≅ (semantics p).institution :=
  equationIso _ _ (Presentation.mlir.equations p) modelsIso (fun _ _ _ => Iff.rfl)

/-- Both the signature arrows and models on the target are independently
specified. The sentences retain the explicit links and finite-return classes. -/
noncomputable def forward :
    Presentation.mlir.normalizedSemantics.institution ≅ WordSignature.pack ⋙ institution p :=
  equationsIso p ≪≫ (WordSignature.equivalence.funInvIdAssoc _).symm

noncomputable def backward :
    institution p ≅ WordSignature.unpack ⋙ Presentation.mlir.normalizedSemantics.institution :=
  reverseIso WordSignature.equivalence (forward p)

theorem forward_backward (O : OpSignature) :
    (forward p).hom.app O ≫ (backward p).hom.app (WordSignature.pack.obj O) =
      Presentation.mlir.normalizedSemantics.institution.map (WordSignature.equivalence.unit.app O) :=
  forward_reverse WordSignature.equivalence (forward p) O

theorem backward_forward (A : WordSignature) :
    (backward p).hom.app A ≫ (forward p).hom.app (WordSignature.unpack.obj A) =
      (institution p).map (WordSignature.equivalence.counitInv.app A) :=
  reverse_forward WordSignature.equivalence (forward p) A

end Packed

theorem lexicalSentence_map (s : Sentence Presentation.mlir.raw O) (f : O ⟶ P) :
    lexicalSentence (s.map f) = (lexicalSentence s).map (sigMap f) :=
  congrArg (fun h => Sentence.mk (vocab s.source) h (lexicalSentence s).equation)
    (signatures.map_comp s.link f)

theorem ordinarySentence_map (s : Sentence Presentation.mlir.raw O) (f : O ⟶ P) :
    ordinarySentence (s.map f) = (ordinarySentence s).map (sigMap f) :=
  congrArg (fun h => Sentence.mk (vocab s.source) h (ordinarySentence s).equation)
    (signatures.map_comp s.link f)


/-- Equations can be compared directly in the original, larger institutions,
at the word interpretation of each ambient alphabet. -/
theorem lexical_sat (M : Model O) (s : Sentence Presentation.mlir.raw O) :
    (Freyd.lexical.categorical.room (vocab O)).Sat (relationalModel M) (lexicalSentence s) ↔
      (Presentation.mlir.semantics.room O).Sat ⟨M⟩ s :=
  Proofs.MLIRSSA.CF.lexical_sat M s

theorem ordinary_sat (M : Model O) (s : Sentence Presentation.mlir.raw O) :
    (Freyd.program.categorical.room (vocab O)).Sat (relationalModel M) (ordinarySentence s) ↔
      (Presentation.mlir.semantics.room O).Sat ⟨M⟩ s :=
  Proofs.MLIRSSA.CF.ordinary_sat M s

namespace Indexed

open _root_.SSA.Indexed (Dialect Region Flat trees programs)

variable (d : Dialect) (s : Sentence Presentation.mlir.raw O)

def treeSentence : Sentence (trees d).language (vocab O) :=
  ⟨vocab s.source, sigMap s.link, ⟨([layout s.equation.judgment.inputs], [layout s.equation.judgment.outputs]),
    (Region.split d).classOf (tree d s.equation.lhs.2),
    (Region.split d).classOf (tree d s.equation.rhs.2)⟩⟩

noncomputable def flatSentence : Sentence (programs d).language (vocab O) :=
  ⟨vocab s.source, sigMap s.link, ⟨([layout s.equation.judgment.inputs], [layout s.equation.judgment.outputs]),
    (Flat.split d).classOf (flat d s.equation.lhs.2),
    (Flat.split d).classOf (flat d s.equation.rhs.2)⟩⟩

theorem treeSentence_expand :
    (treeSentence d s).translate (fun S => (trees d).equations S) = lexicalSentence s :=
  congrArg (Sentence.mk (vocab s.source) (sigMap s.link))
    (congrArg₂ (Equation.mk (L := regions) (S := vocab s.source) (lexicalSentence s).equation.judgment)
      (tree_expand d _) (tree_expand d _))

theorem flatSentence_expand :
    (flatSentence d s).translate (fun S => (programs d).equations S) = ordinarySentence s :=
  congrArg (Sentence.mk (vocab s.source) (sigMap s.link))
    (congrArg₂ (Equation.mk (L := SSA.CalculusInstitution.ordinary) (S := vocab s.source)
      (ordinarySentence s).equation.judgment) (flat_expand d _) (flat_expand d _))

theorem tree_sat (M : Model O) :
    (((trees d).semantics Freyd.lexical.categorical).room (vocab O)).Sat (relationalModel M) (treeSentence d s) ↔
      (Presentation.mlir.semantics.room O).Sat ⟨M⟩ s := by
  rw [← lexical_sat, ← treeSentence_expand d]
  rfl

theorem flat_sat (M : Model O) :
    (((programs d).semantics Freyd.program.categorical).room (vocab O)).Sat (relationalModel M) (flatSentence d s) ↔
      (Presentation.mlir.semantics.room O).Sat ⟨M⟩ s := by
  rw [← ordinary_sat, ← flatSentence_expand d]
  rfl

end Indexed
end Silmaril.MLIRSSA.CF
