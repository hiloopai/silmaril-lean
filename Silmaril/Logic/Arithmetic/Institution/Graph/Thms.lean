module

public import Silmaril.Logic.Arithmetic.Institution.Graph.Defs
import Silmaril.Proofs.Logic.Arithmetic.Institution.Graph.Basic

@[expose] public section

namespace Silmaril.Logic.Arithmetic.Institution

open Silmaril.Inst
open Silmaril.Logic.Institution.Examples

/-- Borrowing along both graph edges at the designated models. -/
theorem additive_entails_iff (Γ : Set (UFOL.Sentence Buchi.presburgerSignature))
    (φ : UFOL.Sentence Buchi.presburgerSignature) :
    Buchi.presburger.Entails (S := signature) Γ φ ↔ fullStandardRoom.Entails
      ((compileSentence ∘ presburgerFormula) '' Γ) (compileSentence (presburgerFormula φ)) :=
  Proofs.Logic.Arithmetic.Institution.additive_entails_iff Γ φ

/-- The lifted edge translates sentences by the actual PA compiler. -/
theorem compileLink_sen (φ : Sentence) : (logicGraph.flatInst.I.map compileLink).sen φ =
    compileSentence φ := rfl

/-- The full standard model satisfies the development exactly when `ℕ` satisfies the source context. -/
theorem fullStandard_mem_development_iff (Γ : Context 0) :
    fullStandardModel ∈ (development Γ).models .secondOrder ↔ Satisfies Fin.elim0 Γ :=
  Proofs.Logic.Arithmetic.Institution.fullStandard_mem_development_iff Γ

/-- An actual PA derivation under the node's assumptions yields a local implication in SOA. -/
theorem development_derivation {Γ : Context 0} {φ : Sentence} (d : PAProof Γ φ) :
    (development Γ).LocalImpl .secondOrder {compileSentence φ} :=
  Proofs.Logic.Arithmetic.Institution.development_derivation d

end Silmaril.Logic.Arithmetic.Institution
