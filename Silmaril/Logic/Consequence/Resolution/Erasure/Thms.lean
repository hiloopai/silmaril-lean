module

public import Silmaril.Logic.Consequence.Resolution.Erasure.Defs
public import Silmaril.Logic.Consequence.Refutation.Defs
public import Silmaril.Logic.Consequence.Gentzen.Clausal.Dimacs.Thms
public import Silmaril.Logic.Reduction.Defs
import Silmaril.Proofs.Logic.Consequence.Resolution.Erasure

/-! # Theory erasure of SMT assertions: soundness

Every valuation of the theory atoms that satisfies the assertions induces one DIMACS
assignment satisfying the emitted CNF (`eval_assignment`). The assignment gives each node of
the table one value, read through structural identity (`assignment_var`, `assignment_atom`).
Unsatisfiability of the CNF, for instance from an accepted LRAT refutation, therefore refutes
the assertions (`unsat_of_cnf_unsat`, `reduction`).

The converse is deliberately absent: a satisfying assignment of the CNF is a propositional
model of the abstraction and need not be realized by any model of the erased theory.
-/

public section

namespace Silmaril.Consequence.Resolution.Erasure

open Silmaril.Logic.Smt (SE)
open Silmaril.Logic.SAT (CNF)
open Silmaril.Consequence.Refutation (SatAll Unsat)
open Silmaril.Logic (SoundReduction)

/-- The table numbering is nonzero and injective on every signed node of the clauses. -/
theorem coherent (Γ : List SE) : Gentzen.Clausal.Coherent (var Γ) (clauses Γ) :=
  Proofs.Logic.Consequence.Resolution.Erasure.coherent Γ

/-- Each variable of the table is the truth of its node under the valuation. -/
theorem assignment_var {Γ : List SE} {m : SE → Prop} {t : SE} (ht : t ∈ table Γ) :
    assignment Γ m (var Γ t) = true ↔ Holds m t :=
  Proofs.Logic.Consequence.Resolution.Erasure.assignment_var ht

/-- A theory atom's variable carries exactly the valuation's value of that atom. -/
theorem assignment_atom {Γ : List SE} {m : SE → Prop} {a : SE} (ha : a ∈ atoms Γ) :
    assignment Γ m (var Γ a) = true ↔ m a := by
  obtain ⟨ha, hs⟩ := List.mem_filter.1 ha
  refine (assignment_var ha).trans (Proofs.Logic.Consequence.Resolution.Erasure.holds_atom m ?_)
  revert hs; cases shape a <;> simp

/-- Assertion satisfaction maps into the emitted CNF through the induced assignment. -/
theorem eval_assignment {Γ : List SE} {m : SE → Prop} (h : SatAll Holds m Γ) :
    (cnf Γ).eval (assignment Γ m) = true :=
  Proofs.Logic.Consequence.Resolution.Erasure.eval_assignment h

/-- An unsatisfiable emitted CNF refutes the assertions for every valuation of the atoms. -/
theorem unsat_of_cnf_unsat {Γ : List SE} (h : (cnf Γ).Unsat) : Unsat Holds Γ := fun m hm => by
  have := h (assignment Γ m)
  rw [eval_assignment hm] at this
  exact Bool.noConfusion this

/-- The emitted CNF survives the existing DIMACS writer and reader unchanged. -/
theorem dimacs_roundtrip (Γ : List SE) : Silmaril.Logic.SAT.Dimacs.cnf (Silmaril.Logic.SAT.Dimacs.write (cnf Γ)) = cnf Γ :=
  Gentzen.Clausal.cnf_write_encode (coherent Γ)

/-- Theory erasure as a sound reduction from propositional SMT refutation to DIMACS UNSAT. -/
@[expose] def reduction : SoundReduction (Unsat Holds) CNF.Unsat :=
  SoundReduction.ofFunction cnf fun _ => unsat_of_cnf_unsat

end Silmaril.Consequence.Resolution.Erasure
