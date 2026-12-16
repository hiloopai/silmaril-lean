module

public import Silmaril.Calculi.MLIRSSA.CF.Institution.Thms

/-!
Exact expansion quotients on the SSA targets. These retain distinctions
between binary programs with equal finite-return relations.
-/

@[expose] public section

namespace Silmaril.MLIRSSA.CF.Indexed.Target

open CategoryTheory Logic.Institution
open SSA.CalculusInstitution SSA.IndexedProducts
open MLIR.Pure (OpSignature)

variable (t : Target) (d : SSA.Indexed.Dialect) {O : OpSignature} {a : Interface}

def spellings : TermPresentation t.binary.raw where
  Raw {O} a := (Presentation.forms d t).Code O a
  split _ := t.split d

/-- Bijection on equations and on linked sentences, with the same reducts. -/
def syntaxIso :
    ((t.spellings d).semantics t.binary.semantics).institution ≅ t.binary.semantics.institution :=
  (t.spellings d).iso t.binary.semantics

def normalize (O : OpSignature) (e : Equation (Presentation.forms d t).raw O) :
    Equation (t.spellings d).language O :=
  ⟨e.judgment, (t.split d).classOf e.lhs, (t.split d).classOf e.rhs⟩

theorem holds_normalize (M : Model O) (e : Equation (Presentation.forms d t).raw O) :
    ((t.spellings d).semantics t.binary.semantics).Holds ⟨M⟩ (t.normalize d O e) ↔
      (Presentation.forms d t).semantics.Holds ⟨M⟩ e := by
  change _ ↔ (Presentation.forms d t).observe M e.lhs = (Presentation.forms d t).observe M e.rhs
  erw [observe_expand, observe_expand]
  rfl

/-- Forget constructor spellings even on independently supplied code. -/
def normalizeCoHom : Inst.CoHom (Presentation.forms d t).semantics.inst
    ((t.spellings d).semantics t.binary.semantics).inst :=
  Semantics.comorphism _ _ (t.normalize d) (𝟙 models) (fun _ M e => t.holds_normalize d M.as e)

/-- The two paths from MLIR to binary equations agree literally. -/
theorem lower_commutes (e : Equation Presentation.mlir.raw O) :
    (t.spellings d).equations O (t.normalize d O ((Presentation.forms d t).lowerEquation O e)) =
      t.binary.lowerEquation O e :=
  congrArg₂ (Equation.mk (L := t.binary.raw) (S := O) e.judgment) (t.expand_compile d e.lhs) (t.expand_compile d e.rhs)

/-- A syntactic certificate on any proposed indexed program suffices to
compare all of its exits, without a totality assumption on the graph. -/
theorem validate_expansion (M : Model O) (g : Program O a) (c : (Presentation.forms d t).Code O a)
    (cert : (t.split d).expand c = t.binary.compile g) :
    (Presentation.forms d t).observe M c = Presentation.encoded M.eval (returns M.eval g.2) := by
  rw [observe_expand, cert, Presentation.observe_compile]

end Silmaril.MLIRSSA.CF.Indexed.Target
