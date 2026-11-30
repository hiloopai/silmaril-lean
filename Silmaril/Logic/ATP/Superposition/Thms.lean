module

public import Silmaril.Logic.ATP.Superposition.Defs
public import Silmaril.Logic.Consequence.Derivation.Thms
import Silmaril.Proofs.Logic.ATP.Superposition.Soundness

@[expose] public section

namespace Silmaril.Logic.ATP.Superposition

open Silmaril.Consequence Silmaril.Logic.Institution.Examples

variable {S : FOL.Signature} {k : Nat} {Γ : Fin k → S.S}

/-- A successful decode preserves truth at each assignment in the same structure. -/
theorem decode_holds (M : FOL.Structure S) (a : ∀ i, M.carrier (Γ i))
    (p : FOL.Formula S Γ) {c : Clause S Γ} (h : decode p = some c) :
    p.Holds M a ↔ c.SatAt M a :=
  Proofs.Logic.ATP.Superposition.decode_holds M a p h

/-- Encoding and reading back keeps each literal, its sign, and its list position. -/
theorem decode_toMatrix (c : Clause S Γ) : decode c.toMatrix = some c :=
  Proofs.Logic.ATP.Superposition.decode_toMatrix c

/-- The explicit binders range over exactly the assignments of the declared context. -/
theorem holds_universalClosure (M : FOL.Structure S) (p : FOL.Formula S Γ) :
    (universalClosure p).Holds M ↔ ∀ a : ∀ i, M.carrier (Γ i), p.Holds M a :=
  Proofs.Logic.ATP.Superposition.holds_universalClosure M p

/-- Successful translation of the matrix yields equivalent universally closed judgments. -/
theorem decode_holds_closed (M : FOL.Structure S) (p : FOL.Formula S Γ)
    {c : Clause S Γ} (h : decode p = some c) :
    (universalClosure p).Holds M ↔ ClosedClause.Holds M ⟨k, Γ, c⟩ :=
  (holds_universalClosure M p).trans (forall_congr' fun a => decode_holds M a p h)

theorem ClosedClause.holds_toSentence (M : FOL.Structure S) (c : ClosedClause S) :
    c.toSentence.Holds M ↔ c.Holds M :=
  decode_holds_closed M _ (decode_toMatrix c.literals)

/-- Each scoped rule preserves universally closed clause satisfaction. -/
theorem locallySound (gt : ∀ {s}, GroundTerm S s → GroundTerm S s → Prop) :
    (calculus gt).LocallySound ClosedClause.Holds :=
  Proofs.Logic.ATP.Superposition.locallySound gt

/-- Valid indexed lines preserve truth from the stated assumptions to their final clause. -/
theorem linearDerives_sound {gt : ∀ {s}, GroundTerm S s → GroundTerm S s → Prop}
    {ps : List (ClosedClause S)} {c : ClosedClause S} (h : (calculus gt).linearDerives ps c)
    (M : FOL.Structure S) (hps : ∀ p ∈ ps, p.Holds M) : c.Holds M :=
  (calculus gt).derives_soundFor (locallySound gt) _ _
    (by simpa only [DerivationSystem.linearDerives_eq] using h) M hps

end Silmaril.Logic.ATP.Superposition
