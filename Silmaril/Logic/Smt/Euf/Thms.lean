module

public import Silmaril.Logic.Smt.Euf.Defs
import Silmaril.Proofs.Logic.Smt.Euf.Complete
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

theorem closure_assume {equalities : List (Atom A)} {e : Atom A} (he : e ∈ equalities) :
    Closure equalities e.lhs e.rhs :=
  Proofs.Logic.Smt.Euf.closure_assume he

/-- Replay of an accepted receipt supplies precisely the closure judgment at its endpoints. -/
theorem checkEquality_closure [DecidableEq U] (ops : OpMatch A)
    {equalities : List (Atom A)} {e : Atom A} {receipt : Receipt equalities e.sort}
    (accepted : (checkEquality ops e receipt).isSome = true) : Closure equalities e.lhs e.rhs :=
  ((checkEquality ops e receipt).get accepted).down

theorem closure_sound {equalities : List (Atom A)} {e : Atom A}
    (derived : Closure equalities e.lhs e.rhs) (M : Uflia.Model A)
    (h : ∀ a ∈ equalities, M.Holds a.toSmt) : M.Holds e.toSmt :=
  Proofs.Logic.Smt.Euf.closure_sound derived M h

/-- The accepted atom holds in every SMT model of the supplied positive premises. -/
theorem checkEquality_sound [DecidableEq U] (ops : OpMatch A)
    {equalities : List (Atom A)} {e : Atom A} {receipt : Receipt equalities e.sort}
    (accepted : (checkEquality ops e receipt).isSome = true) (M : Uflia.Model A)
    (h : ∀ a ∈ equalities, M.Holds a.toSmt) : M.Holds e.toSmt :=
  closure_sound (checkEquality_closure ops accepted) M h

theorem checkConflict_collapsed [DecidableEq U] (ops : OpMatch A) {p : Problem A}
    {c : Conflict p} (accepted : checkConflict ops c = true) : p.Collapsed :=
  ⟨p.disequalities[c.index], List.getElem_mem _, checkEquality_closure ops accepted⟩

/-- A collapsed disequality refutes the trail in the existing SMT semantics.
This implication allows arbitrary UF profiles, including interpreted sorts. -/
theorem Problem.unsat_of_collapsed {p : Problem A} (collapsed : p.Collapsed) : p.toSmt.Unsat :=
  Proofs.Logic.Smt.Euf.unsat_of_collapsed collapsed

/-- Acceptance refutes the conjunction in the existing SMT model semantics. -/
theorem checkConflict_sound [DecidableEq U] (ops : OpMatch A) {p : Problem A}
    {c : Conflict p} (accepted : checkConflict ops c = true) : p.toSmt.Unsat :=
  Problem.unsat_of_collapsed (checkConflict_collapsed ops accepted)

/-- One UFLIA model realizes exactly the closure classes of all user-sort ground terms.
Its user carriers are inhabited, even for sorts without ground terms. -/
theorem exists_model_eval_eq_iff_closure (equalities : List (Atom A)) :
    ∃ M : Uflia.Model A, ∀ (e : Atom A), e.UsesUserSorts →
      (M.eval (Term.toSmt e.lhs) = M.eval (Term.toSmt e.rhs) ↔ Closure equalities e.lhs e.rhs) :=
  Proofs.Logic.Smt.Euf.exists_model_eval_eq_iff_closure equalities

/-- Declarative completeness for a conjunction of ground atoms over user sorts. -/
theorem Problem.sat_iff_not_collapsed {p : Problem A} (pure : p.UsesUserSorts) :
    p.toSmt.Sat ↔ ¬ p.Collapsed :=
  ⟨fun sat collapsed => Problem.unsat_of_collapsed collapsed sat,
    Proofs.Logic.Smt.Euf.sat_of_not_collapsed pure⟩

theorem Problem.unsat_iff_collapsed {p : Problem A} (pure : p.UsesUserSorts) :
    p.toSmt.Unsat ↔ p.Collapsed :=
  (not_congr (Problem.sat_iff_not_collapsed pure)).trans Classical.not_not

end Silmaril.Logic.Smt.Euf
