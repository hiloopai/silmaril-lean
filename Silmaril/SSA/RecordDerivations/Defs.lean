module

public import Silmaril.SSA.BasePreservation.Endpoints.Thms
public import Silmaril.SSA.RecordSaturation.Thms

/-!
# The outer label inferences in a refined SSA derivation

New definitions for Neel Krishnaswami's *ssa-v2*. See the [guide](README.md).
-/

@[expose] public section
namespace SSA.RecordDerivations

open Ref SSA.Std BaseStructure BasePreservation.Escape
variable {N : Type} [DecidableEq N] [Infinite N]

/-- A label inference whose two terms determine the subterms to compare,
or a law that holds wherever its two terms type. -/
def Direct (b : Rule) : Prop := b ≠ .transLab ∧ b ≠ .fixUnique ∧ b ≠ .fixSim

/-- Check a rule predicate only while descending through label equations.
At a region equation or a typing, take the entire original derivation.
In particular a lambda body has access to all 123 rules. -/
inductive Outer (R : Rule → Prop) : Site.J N → Prop
  | reg {m L r P ε} : Proven (.reg m L r P ε) → Outer R (.reg m L r P ε)
  | lab {m L t M} : Proven (.lab m L t M) → Outer R (.lab m L t M)
  | eqReg {L r s P} : Proven (.eqReg L r s P) → Outer R (.eqReg L r s P)
  | eqLab {X : Site.J N → Prop} {b L t u M} : R b →
      Step (specs N) (HeapTypicality.effects N) X b (.eqLab L t u M) →
      (∀ j, X j → Outer R j) → Outer R (.eqLab L t u M)

/-- Allow *unrestricted* transitivity and record operations along the label
path. Stoup lets and loops may occur in the terms, and any inference on them
may be used below a typing or a region equation. -/
def RecordRule : Rule → Prop
  | .congSletLab | .stoupBetaLab | .congFix | .fixBeta | .fixNat | .fixDiag
    | .fixUnique | .fixSim => False
  | _ => True

end SSA.RecordDerivations
