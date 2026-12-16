module

public import Silmaril.Calculi.MLIRSSA.CF.Institution.Defs
import Silmaril.Proofs.Calculi.MLIRSSA.CF.Institution.Comparison

/-! Comparisons over the common, non-discrete category of pure CF alphabets. -/

@[expose] public section

namespace Silmaril.MLIRSSA.CF.Presentation

open MLIR.Pure (OpSignature Eval)
open CategoryTheory Logic.Institution
open SSA.CalculusInstitution SSA.IndexedProducts

variable {O : OpSignature} {a : Interface} (p q : Presentation)

theorem encoded_injective (ev : Eval O) : Function.Injective (encoded (a := a) ev) :=
  Proofs.MLIRSSA.CF.encoded_injective ev

theorem observe_compile (M : Model O) (g : Program O a) :
    p.observe M (p.compile g) = encoded M.eval (returns M.eval g.2) :=
  Proofs.MLIRSSA.CF.observe_compile p M g

/-- An exact description of the quotient, independent of the chosen target. -/
theorem class_eq (g h : Program O a) :
    p.classOf g = p.classOf h ↔ ∀ ev : Eval O, returns ev g.2 = returns ev h.2 :=
  Proofs.MLIRSSA.CF.class_eq p g h

theorem classes_eq (O : OpSignature) (a : Interface) : p.Classes O a = q.Classes O a := by
  unfold Classes
  simp only [observe_compile]

def classEquiv (O : OpSignature) (a : Interface) : p.Classes O a ≃ q.Classes O a :=
  Equiv.subtypeEquivRight (by rw [classes_eq p q O a]; exact fun _ => Iff.rfl)

theorem classEquiv_compile (g : Program O a) :
    p.classEquiv q O a (p.classOf g) = q.classOf g :=
  Subtype.ext (funext fun M => (p.observe_compile M g).trans (q.observe_compile M g).symm)

def equations (O : OpSignature) : Equation p.normalized O ≃ Equation q.normalized O where
  toFun e := ⟨e.judgment, p.classEquiv q O _ e.lhs, p.classEquiv q O _ e.rhs⟩
  invFun e := ⟨e.judgment, q.classEquiv p O _ e.lhs, q.classEquiv p O _ e.rhs⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A natural equivalence of typed equation institutions. Signatures and their
model reducts are shared, including maps that identify operation symbols. -/
def iso : p.normalizedSemantics.institution ≅ q.normalizedSemantics.institution :=
  equationIso _ _ (p.equations q) (Iso.refl models) (fun _ _ _ => Iff.rfl)

def institutions :
    (show CoIns from p.normalizedSemantics.inst) ≅ (show CoIns from q.normalizedSemantics.inst) :=
  coInsIso (p.iso q)

/-- The raw target can contain programs outside the image. -/
noncomputable def lowerEquation (O : OpSignature) (e : Equation mlir.raw O) : Equation p.raw O :=
  ⟨e.judgment, p.compile e.lhs, p.compile e.rhs⟩

theorem holds_lower (M : Model O) (e : Equation mlir.raw O) :
    p.semantics.Holds ⟨M⟩ (p.lowerEquation O e) ↔ mlir.semantics.Holds ⟨M⟩ e := by
  change p.observe M (p.compile e.lhs) = p.observe M (p.compile e.rhs) ↔ _
  erw [observe_compile, observe_compile]
  rfl

/-- Sound and reflecting on equations over raw graphs. No inverse on raw syntax. -/
noncomputable def comorphism : Inst.CoHom mlir.semantics.inst p.semantics.inst :=
  Semantics.comorphism _ _ p.lowerEquation (𝟙 models) (fun _ M e => p.holds_lower M.as e)

/-- Validate a candidate target, including all its possible native exits. -/
theorem validate (M : Model O) (g h : Program O a) (r : p.Code O a)
    (cert : p.observe M r = p.observe M (p.compile h)) :
    p.observe M r = p.observe M (p.compile g) ↔ returns M.eval h.2 = returns M.eval g.2 := by
  rw [cert, observe_compile, observe_compile]
  exact (encoded_injective M.eval).eq_iff

end Silmaril.MLIRSSA.CF.Presentation
