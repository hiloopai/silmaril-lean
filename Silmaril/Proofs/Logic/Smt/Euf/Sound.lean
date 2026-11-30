module

public import Silmaril.Logic.Smt.Euf.Defs
import Silmaril.Logic.Egg.Core.Thms

public section

namespace Silmaril.Proofs.Logic.Smt.Euf

open Silmaril.Logic.Smt.Euf
open Silmaril.Logic.Smt
open Silmaril.Logic.Egg

variable {U : Type} {A : Uflia.Signature U}

private def eggModel (M : Uflia.Model A) : Core.Model (signature A) :=
  ⟨M.carriers.value, M.operation⟩

private theorem eval_toSmt (M : Uflia.Model A) :
    ∀ {s : Uflia.SortCode U} (t : Term A s),
      M.eval (Term.toSmt t) = t.eval (eggModel M) (fun i => i.elim0)
  | _, .var i => i.elim0
  | _, .app op args => congrArg (M.operation op) (funext fun i => eval_toSmt M (args i))

theorem atom_holds_iff (M : Uflia.Model A) (e : Atom A) :
    M.Holds (Atom.toSmt e) ↔ M.eval (Term.toSmt e.lhs) = M.eval (Term.toSmt e.rhs) := by
  classical
  change decide (M.eval (Term.toSmt e.lhs) = M.eval (Term.toSmt e.rhs)) = true ↔ _
  simp only [decide_eq_true_eq]

theorem disequality_holds_iff (M : Uflia.Model A) (e : Atom A) :
    M.Holds (Atom.toSmtDisequality e) ↔
      M.eval (Term.toSmt e.lhs) ≠ M.eval (Term.toSmt e.rhs) := by
  change (!M.eval (Atom.toSmt e)) = true ↔ _
  rw [Bool.not_eq_true', ← Bool.not_eq_true]
  exact not_congr (atom_holds_iff M e)

private theorem rule_holds {M : Uflia.Model A} {equalities : List (Atom A)}
    (h : ∀ e ∈ equalities, M.Holds (Atom.toSmt e)) :
    ∀ r ∈ rules equalities, r.Holds (eggModel M) := by
  intro r hr
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
  intro ρ _
  have : ρ = (fun i => i.elim0) := funext fun i => i.elim0
  subst ρ
  change e.lhs.eval (eggModel M) (fun i => i.elim0) = e.rhs.eval (eggModel M) (fun i => i.elim0)
  rw [← eval_toSmt M, ← eval_toSmt M]
  exact (atom_holds_iff M e).mp (h e he)

theorem checkEquality_sound [DecidableEq U] (ops : OpMatch A)
    {equalities : List (Atom A)} {e : Atom A} {receipt : Receipt equalities e.sort}
    (accepted : (checkEquality ops e receipt).isSome = true) (M : Uflia.Model A)
    (h : ∀ a ∈ equalities, M.Holds (Atom.toSmt a)) :
    M.Holds (Atom.toSmt e) := by
  apply (atom_holds_iff M e).mpr
  rw [eval_toSmt, eval_toSmt]
  exact Core.explanation_sound (eggModel M) (fun i => i.elim0) (rule_holds h)
    (fun _ member => False.elim member) ((checkEquality ops e receipt).get accepted).down

theorem checkConflict_sound [DecidableEq U] (ops : OpMatch A) {p : Problem A}
    {c : Conflict p} (accepted : checkConflict ops c = true) :
    p.toSmt.Unsat := by
  intro sat
  obtain ⟨M, hM⟩ := sat
  have eq := checkEquality_sound ops (e := p.disequalities[c.index]) (receipt := c.receipt)
    accepted M fun e he => hM _ (List.mem_append_left _ (List.mem_map_of_mem he))
  have ne := hM (Atom.toSmtDisequality p.disequalities[c.index])
    (List.mem_append_right _ (List.mem_map_of_mem (List.getElem_mem _)))
  exact (disequality_holds_iff M _).mp ne ((atom_holds_iff M _).mp eq)

end Silmaril.Proofs.Logic.Smt.Euf
