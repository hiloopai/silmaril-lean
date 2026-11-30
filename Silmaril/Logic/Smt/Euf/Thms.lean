module

public import Silmaril.Logic.Smt.Euf.Defs
import Silmaril.Proofs.Logic.Smt.Euf.Sound

public section

namespace Silmaril.Logic.Smt.Euf

variable {U : Type} {A : Uflia.Signature U}

theorem Atom.holds_iff (M : Uflia.Model A) (e : Atom A) :
    M.Holds e.toSmt ↔ M.eval (Term.toSmt e.lhs) = M.eval (Term.toSmt e.rhs) :=
  Proofs.Logic.Smt.Euf.atom_holds_iff M e

theorem Atom.disequality_holds_iff (M : Uflia.Model A) (e : Atom A) :
    M.Holds e.toSmtDisequality ↔ M.eval (Term.toSmt e.lhs) ≠ M.eval (Term.toSmt e.rhs) :=
  Proofs.Logic.Smt.Euf.disequality_holds_iff M e

/-- The accepted atom holds in every SMT model of the supplied positive premises. -/
theorem checkEquality_sound [DecidableEq U] (ops : OpMatch A)
    {equalities : List (Atom A)} {e : Atom A} {receipt : Receipt equalities e.sort}
    (accepted : (checkEquality ops e receipt).isSome = true) (M : Uflia.Model A)
    (h : ∀ a ∈ equalities, M.Holds a.toSmt) : M.Holds e.toSmt :=
  Proofs.Logic.Smt.Euf.checkEquality_sound ops accepted M h

/-- Acceptance refutes the conjunction in the existing SMT model semantics. -/
theorem checkConflict_sound [DecidableEq U] (ops : OpMatch A) {p : Problem A}
    {c : Conflict p} (accepted : checkConflict ops c = true) : p.toSmt.Unsat :=
  Proofs.Logic.Smt.Euf.checkConflict_sound ops accepted

end Silmaril.Logic.Smt.Euf
