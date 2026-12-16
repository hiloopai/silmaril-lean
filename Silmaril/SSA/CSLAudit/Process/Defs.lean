module

public import Silmaril.SSA.SeparationInstitution.Presentation.Processes

/-!
# Total correctness under changing frames

New Silmaril semantics for the generic process model. The least predicate
parallels Neel Krishnaswami's total safety in *ssa-v2*, concurrent §5.7.
Here each control must itself be able to advance or exit under every
compatible frame. Waiting on an obligation requires the native thread logic.
-/

@[expose] public section

namespace Silmaril.SSA.SeparationInstitution

open Silmaril.Logic.Separation (Resource)

namespace Process

variable {R : Resource} {S X : Type}

/-- One local step, with progress and the successor annotation `A`. -/
structure Advances (m : Process R S X) (I : S → Set R.carrier)
    (Q : X → Set R.carrier) (A : m.Control → Set R.carrier)
    (c : m.Control) (a : R.carrier) : Prop where
  exits : ∀ x, m.exits c x → a ∈ Q x
  fault : ∀ {s w F}, w ∈ R.sep (R.sep {a} F) (I s) → ¬ m.fault c s w
  progress : ∀ {s w F}, w ∈ R.sep (R.sep {a} F) (I s) →
    (∃ x, m.exits c x) ∨ ∃ d t v, m.step c s w d t v
  step : ∀ {s w d t v F}, w ∈ R.sep (R.sep {a} F) (I s) →
    m.step c s w d t v → v ∈ R.sep (R.sep (A d) F) (I t)

/-- Least fixed point. Each possible successor has a strictly smaller
derivation, even when the current control also admits an exit. -/
inductive Must (m : Process R S X) (I : S → Set R.carrier) (Q : X → Set R.carrier) :
    m.Control → R.carrier → Prop where
  | intro {A : m.Control → Set R.carrier} {c a} (now : m.Advances I Q A c a)
      (next : ∀ d b, b ∈ A d → Must m I Q d b) : Must m I Q c a

def Total (m : Process R S X) (I : S → Set R.carrier)
    (P : Set R.carrier) (Q : X → Set R.carrier) : Prop :=
  ∀ a ∈ P, m.Must I Q m.start a

end Process

/-- Same programs, formulas and models as the partial interpretation. -/
def totalProcessSemantics (V : Vocabulary) (k : ∀ R, V.Constant → V.Proc R)
    (b : ∀ R, V.Binary → V.Proc R → V.Proc R → V.Proc R) : Semantics V :=
  { processSemantics V k b with valid := fun _ => Process.Total }

end Silmaril.SSA.SeparationInstitution
