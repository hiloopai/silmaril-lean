module

public import Silmaril.Calculi.MLIRSSA.CF.Institution.Spelling
public import Silmaril.SSA.MLIRSSA.CF.Signature.Thms

/-! Independent packet models and the fixed-word signature category. -/

@[expose] public section

namespace Silmaril.MLIRSSA.CF

open MLIR.Pure (OpSignature)
open CategoryTheory Opposite
open SSA.CalculusInstitution

/-- All functions on the packed operand profiles. The i1 test is built in. -/
structure Packed (O : OpSignature) where
  op : ∀ {A w}, O A w → Payload A → Word w

namespace Packed

variable {O P : OpSignature}

def ofModel (M : Model O) : Packed O :=
  ⟨fun {A _} p x => M.eval p (fields A x)⟩

def model (M : Packed O) : Model O :=
  ⟨fun p x => M.op p (payload x)⟩

def reduct (f : O ⟶ P) (M : Packed P) : Packed O :=
  ⟨fun {A w} p => M.op (f A w p)⟩

def models : OpSignatureᵒᵖ ⥤ Cat.{0,0} where
  obj O := Cat.of (Discrete (Packed O.unop))
  map f := ⟨Discrete.functor (fun M => Discrete.mk (M.reduct f.unop))⟩
  map_id _ := Cat.Hom.ext (CategoryTheory.Functor.ext (fun _ => rfl))
  map_comp _ _ := Cat.Hom.ext (CategoryTheory.Functor.ext (fun _ => rfl))

def semantics (p : Presentation) : Semantics p.normalized where
  models := models
  Den _ a := Presentation.Outcome a
  eval M _ c := c.val M.as.model

/-- Ambient vocabulary changes by actual word-sort-preserving SSA maps.
Linked local equations use the equivalent alphabet of the ambient signature. -/
noncomputable def institution (p : Presentation) :=
  WordSignature.unpack ⋙ (semantics p).institution

end Packed

/-- A linked CF equation, translated into the full lexical SSA language. -/
def lexicalSentence {O : OpSignature} (e : Sentence Presentation.mlir.raw O) :
    Sentence regions (vocab O) :=
  ⟨vocab e.source, sigMap e.link, ⟨([layout e.equation.judgment.inputs], [layout e.equation.judgment.outputs]),
    lexical e.equation.lhs.2, lexical e.equation.rhs.2⟩⟩

noncomputable def ordinarySentence {O : OpSignature} (e : Sentence Presentation.mlir.raw O) :
    Sentence SSA.CalculusInstitution.ordinary (vocab O) :=
  ⟨vocab e.source, sigMap e.link, ⟨([layout e.equation.judgment.inputs], [layout e.equation.judgment.outputs]),
    ordinary e.equation.lhs.2, ordinary e.equation.rhs.2⟩⟩

def relationalModel {O : OpSignature} (M : Model O) :
    (Freyd.lexical.{0,0,1}.categorical.room (vocab O)).Mod :=
  ⟨⟨⟨Type, SSA.TypeModel.rel⟩, interp M.eval⟩⟩

end Silmaril.MLIRSSA.CF
