module

public import Silmaril.SSA.GhostWitnesses.Choice.Defs

import Silmaril.Proofs.SSA.GhostWitnesses.Choice

/-! Neel Krishnaswami's theory §5.3. Counterexamples with both framed
endpoint triples on the standard heap. -/

public section

namespace SSA.GhostWitnesses.Choice

open Nom SepAlg Ref Machine SSA.Std
open scoped Pointwise

/-- Either program is safe on every frame and returns with its heap unchanged. -/
theorem endpoints (b c : Bool) : TypReg post (program b c) pre :=
  Proofs.endpoints b c

/-- This includes both presuppositions of the congruence premises, at
any refinement of the heap when the selected witness is the left injection. -/
theorem premise (P : Assn (model ℕ) [bit]) :
    EqReg post.wk (tail true) (tail false) (P.and (Assn.eqTop zero)) :=
  Proofs.premise P

/-- Dropping the witness condition from either congruence gives a false equation. -/
theorem not_congr (b : Bool) : ¬ AgreeReg (program b true) (program b false) pre :=
  Proofs.not_congr b

/-- Replacing observe by the selected witness also fails. -/
theorem not_observe :
    TypReg post ((tail true).subst₁ zero) pre ∧
    ¬ AgreeReg (program true true) ((tail true).subst₁ zero) pre :=
  Proofs.not_observe

end SSA.GhostWitnesses.Choice
