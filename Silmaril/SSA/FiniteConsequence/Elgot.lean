module

public import Silmaril.SSA.FiniteConsequence.Iteration
import Silmaril.Proofs.SSA.FiniteConsequence.Continuation
import Silmaril.Proofs.SSA.FiniteConsequence.Feedback
import Silmaril.Proofs.SSA.FiniteConsequence.Uniformity

/-! # The indexed Elgot Freyd model of relations with ideals on Set -/

@[expose] public section

namespace Silmaril.SSA.FiniteConsequence

open _root_.SSA
universe u

/-- An unrestricted background for Krishnaswami's semantics, with
uniformity for every pure simulation, including in a parameter context. -/
def ideals : IndexedElgotFreyd.{u} (Type u) where
  toIndexedFreyd := freyd
  iter := Arrow.iter
  reidx_iter u g := by exact Silmaril.Proofs.SSA.FiniteConsequence.reidx_iter u g
  iter_fix g := by exact Silmaril.Proofs.SSA.FiniteConsequence.iter_fix g
  iter_bind g h := by exact Silmaril.Proofs.SSA.FiniteConsequence.iter_bind g h
  iter_codiag g := by exact Silmaril.Proofs.SSA.FiniteConsequence.iter_codiag g
  iter_unif h g g' a := by exact Silmaril.Proofs.SSA.FiniteConsequence.iter_unif h g g' a

end Silmaril.SSA.FiniteConsequence
