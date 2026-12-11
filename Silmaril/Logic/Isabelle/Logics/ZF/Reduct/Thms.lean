module

public import Silmaril.Logic.Isabelle.Logics.ZF.Thms
import Silmaril.Proofs.Logic.Isabelle.Logics.ZF.Reduct.Basic

/-! # The strong semantic schemes characterize native set.mm models -/

public section

namespace Silmaril.Logic.Isabelle.Logics.ZF

variable {M : Type*} [Membership M M]

theorem Algebra.irrefl (A : Algebra M) (x : M) : x ∉ x :=
  Proofs.Logic.Isabelle.Logics.ZF.Reduct.irrefl A x

/-- The set.mm infinity principle at an arbitrary starting point. -/
theorem Algebra.exists_inf (A : Algebra M) (a : M) :
    ∃ b : M, a ∈ b ∧ ∀ z ∈ b, ∃ w : M, z ∈ w ∧ w ∈ b :=
  Proofs.Logic.Isabelle.Logics.ZF.Reduct.exists_inf A a

/-- Forgetting the named operations gives a model of every native semantic scheme. -/
theorem Algebra.toSetTheory (A : Algebra M) (V : Type*) [DecidableEq V] : SetTheory.ZF M V :=
  Proofs.Logic.Isabelle.Logics.ZF.Reduct.toSetTheory A V

/-- Characterization of which membership structures admit the named operations.
Both sides use arbitrary predicates for replacement. -/
theorem algebra_iff [Nonempty M] : Nonempty (Algebra M) ↔ SetTheory.ZF M (Fin 4) :=
  ⟨fun ⟨A⟩ => A.toSetTheory _, algebra_nonempty⟩

theorem algebra_iff_all [Nonempty M] : Nonempty (Algebra M) ↔ ∀ n, SetTheory.ZF M (Fin n) :=
  ⟨fun ⟨A⟩ n => A.toSetTheory (Fin n), fun h => algebra_nonempty (h 4)⟩

end Silmaril.Logic.Isabelle.Logics.ZF
