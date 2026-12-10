module

public import Silmaril.Logic.Isabelle.Logics.ZF.Thms
import Silmaril.Proofs.Logic.Isabelle.Logics.ZF.EmptySet

/-! # Derive the native empty-set sentence from the ZF_Base rules -/

public section

namespace Silmaril.Logic.Isabelle.Logics.ZF

open FOL (Term Formula)

/-- The nowhere-defined predicate is functional. Its image has no members. -/
theorem not_mem_false_image {k l} {Γ : List (Formula k)} (a b : Term k) (σ : Fin l → Term k) :
    system.derives [] ⟨k, Γ, (mem b (primReplace a .bot σ)).neg⟩ :=
  Proofs.Logic.Isabelle.Logics.ZF.EmptySet.not_mem_false_image a b σ

/-- Foundation identifies the empty image with zero. -/
theorem no_mem_zero : system.derives [] ⟨0, [], .all (mem (.var 0) zero).neg⟩ :=
  Proofs.Logic.Isabelle.Logics.ZF.EmptySet.no_mem_zero

/-- The same sentence as the independent set.mm proof `SetTheory.Inductive.ZF.emptySetProof`. -/
theorem native_emptySet : system.derives [] (judgment [] SetTheory.Inductive.ZF.emptySet) :=
  Proofs.Logic.Isabelle.Logics.ZF.EmptySet.native_emptySet

end Silmaril.Logic.Isabelle.Logics.ZF
