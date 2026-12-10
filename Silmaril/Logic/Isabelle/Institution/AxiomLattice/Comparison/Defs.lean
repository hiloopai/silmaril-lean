module

public import Silmaril.Logic.Institution.AxiomFamily.Lattice.Thms
public import Silmaril.Logic.Isabelle.Derivation.Lattice.Fibers

@[expose] public section

/-! # The inclusion of semantically closed theories into deductively closed theories -/

namespace Silmaril.Logic.Isabelle

open CategoryTheory Institution
open Institution.AxiomFamily (semanticClosure)

universe u

/-- For standard Pure models, soundness gives the inclusion. -/
theorem deductiveClosure_le_semanticClosure (A : Axioms) :
    Derivation.closure A ≤ AxiomFamily.semanticClosure Pure.inst.{u} A :=
  fun S φ h => (AxiomFamily.entails_empty_iff Pure.inst.{u} S A φ).mp
    (logic_sound A S ∅ φ ((Derivation.mem_closure A S φ).mp h))

/-- Semantic closedness for the standard models entails deductive closedness. -/
theorem deductivelyClosed_of_semanticallyClosed {A : Axioms}
    (h : (semanticClosure Pure.inst.{u}).IsClosed A) : Derivation.closure.IsClosed A :=
  Derivation.closure.isClosed_iff_closure_le.mpr
    ((deductiveClosure_le_semanticClosure.{u} A).trans h.closure_eq.le)

/-- Families closed for the standard models in the chosen universe. -/
abbrev SemanticTheory := (semanticClosure Pure.inst.{u}).Closeds

namespace SemanticTheory

/-- Generate the standard semantic theory of a deductively closed family. -/
def ofDeductive (T : Derivation.ClosedTheory) : SemanticTheory.{u} :=
  (semanticClosure Pure.inst.{u}).toCloseds T.val

/-- Include a semantically closed theory without changing its declarations. -/
def toDeductive : SemanticTheory.{u} ↪o Derivation.ClosedTheory :=
  OrderEmbedding.ofMapLEIff (fun T => ⟨T.val, deductivelyClosed_of_semanticallyClosed T.property⟩)
    (fun _ _ => Iff.rfl)

/-- Closing on the left and including on the right give a Galois insertion. -/
def gi : GaloisInsertion ofDeductive.{u} toDeductive.{u} :=
  GaloisConnection.toGaloisInsertion
    (fun T U => (semanticClosure Pure.inst.{u}).gi.gc T.val U)
    (fun U => (semanticClosure Pure.inst.{u}).le_closure U.val)

/-- The original institution functor restricted to semantically closed presentations. -/
abbrev family : SemanticTheory.{u} ⥤ CoIns.{0, 0, 0, u + 1, u + 1} :=
  (semanticClosure Pure.inst.{u}).gi.gc.monotone_u.functor ⋙ Isabelle.family.{u}

end SemanticTheory

/-- Replace a presentation in the derivability preorder by its theorem family. -/
def deductiveGeneration : Derivation.Deductive ⥤ Derivation.ClosedTheory :=
  Monotone.functor (f := fun D => Derivation.generated D.axioms)
    (fun _ _ h => Derivation.included_iff_generated.mp h)

end Silmaril.Logic.Isabelle
