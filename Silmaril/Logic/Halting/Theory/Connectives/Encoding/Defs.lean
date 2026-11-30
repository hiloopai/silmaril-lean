module

public import Silmaril.Logic.Halting.Theory.Connectives.Defs

/-! # Proof bridges for encodings of compound halting sentences -/

@[expose] public section

namespace Silmaril.Logic.Halting.Theory

open Institution Metatheory.InferenceSystemCat

universe u w m n d

variable {P : Type u} {R : Room.{w, m, n}} {T : Theory.{u, w, m, n, d} P R}

/-- An operation on closed derivations in one target calculus. Encoded halting uses this to
relate its own positive translation to a compound formula about the branches. -/
abbrev ProofTransfer (T : Theory.{u, w, m, n, d} P R) (a b : R.Sen) :=
  T.inference.Derivation a → T.inference.Derivation b

/-- An internal implication theorem supplies a directional bridge by modus ponens. -/
def ProofTransfer.ofImplication (T : Theory.{u, w, m, n, d} P R)
    {imp : R.Sen → R.Sen → R.Sen}
    (modusPonens : ∀ {a b}, T.inference.Derivation (imp a b) → T.ProofTransfer a b)
    {a b : R.Sen} (implication : T.inference.Derivation (imp a b)) : T.ProofTransfer a b :=
  modusPonens implication

namespace Connectives

/-- The projection rules for the target conjunction. -/
structure ConjunctionElimination (K : T.Connectives) where
  left : ∀ {a b}, T.ProofTransfer (K.conj a b) a
  right : ∀ {a b}, T.ProofTransfer (K.conj a b) b

/-- The disjunction property for a single pair of target sentences. -/
def DisjunctionPropertyAt (K : T.Connectives) (a b : R.Sen) : Prop :=
  T.inference.toAmbient.Provable (K.disj a b) →
    T.inference.toAmbient.Provable a ∨ T.inference.toAmbient.Provable b

end Connectives
end Silmaril.Logic.Halting.Theory
