module

public import Silmaril.Logic.Isabelle.Logics.ZF.Algebra.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.ZF.Algebra.Basic

/-! # Expand semantic set.mm ZF by named operations -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.ZF

variable {M : Type*} [Membership M M]

/-- Foundation identifies the image of the nowhere-defined relation with zero. -/
theorem Algebra.not_mem_empty (A : Algebra M) (x : M) : x ∉ A.empty :=
  Proofs.Logic.Isabelle.Logics.ZF.Algebra.not_mem_empty A x

variable [Nonempty M]

/-- Four variables suffice because the native semantic schemes accept arbitrary predicates. -/
theorem algebra_nonempty (h : SetTheory.ZF M (Fin 4)) : Nonempty (Algebra M) :=
  Proofs.Logic.Isabelle.Logics.ZF.Algebra.algebra_nonempty h

noncomputable def algebra (h : SetTheory.ZF M (Fin 4)) : Algebra M :=
  Classical.choice (algebra_nonempty h)

end Silmaril.Logic.Isabelle.Logics.ZF
