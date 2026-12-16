module

public import Silmaril.SSA.FiniteConsequence.Defs
import Silmaril.Proofs.SSA.FiniteConsequence.Sequencing

/-! # The indexed Freyd structure of relations with ideals -/

@[expose] public section

namespace Silmaril.SSA.FiniteConsequence

open _root_.SSA
universe u

/-- The return component is Krishnaswami's relation model. Smallness
of a composite checks both sets of inputs to the two computations. -/
def freyd : IndexedFreyd.{u} (Type u) where
  Hom := Arrow
  reidx u := Arrow.reidx u
  pure f := Arrow.pure f
  bind := Arrow.bind
  case := Arrow.case
  abort := Arrow.pure fun p => p.2.elim
  reidx_id := by exact Silmaril.Proofs.SSA.FiniteConsequence.reidx_id
  reidx_comp u v := by exact Silmaril.Proofs.SSA.FiniteConsequence.reidx_comp u v
  reidx_pure _ _ := rfl
  pure_bind f := by exact Silmaril.Proofs.SSA.FiniteConsequence.pure_bind f
  bind_pure := by exact Silmaril.Proofs.SSA.FiniteConsequence.bind_pure
  bind_assoc := by exact Silmaril.Proofs.SSA.FiniteConsequence.bind_assoc
  reidx_bind u := by exact Silmaril.Proofs.SSA.FiniteConsequence.reidx_bind u
  inl_case := by exact Silmaril.Proofs.SSA.FiniteConsequence.inl_case
  inr_case := by exact Silmaril.Proofs.SSA.FiniteConsequence.inr_case
  case_ext := by exact Silmaril.Proofs.SSA.FiniteConsequence.case_ext
  abort_ext := by exact Silmaril.Proofs.SSA.FiniteConsequence.abort_ext

end Silmaril.SSA.FiniteConsequence
