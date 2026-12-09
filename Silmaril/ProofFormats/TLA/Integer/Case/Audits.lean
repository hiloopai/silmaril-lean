module

import Silmaril.ProofFormats.TLA.Integer.Case.Examples
import Silmaril.Logic.Temporal.TLA.LeafScope.Thms

/-! Transitive axiom audit of the named `CASE` proof of `ScopedGap` resolved by the shared proof
front end under the integer lowering profile, and of the rules it uses. -/

open Silmaril.ProofFormats.TLA
open Silmaril.Logic.Temporal.TLA

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Statement.valid_of_caseOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Statement.valid_of_caseOf

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Statement.valid_of_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Statement.valid_of_cases

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Tree.valid_of_leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Tree.valid_of_leaves

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Tree.valid_of_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Tree.valid_of_scoped

/-- info: 'Silmaril.Logic.Temporal.TLA.LeafScope.names_condition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeafScope.names_condition

/-- info: 'Silmaril.Logic.Temporal.TLA.LeafScope.names_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeafScope.names_branch

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Case.Examples.gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Case.Examples.gap

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Case.Examples.gap_by_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Case.Examples.gap_by_cases

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Case.Examples.first_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Case.Examples.first_valid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Case.Examples.second_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Case.Examples.second_valid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Case.Examples.qed_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Case.Examples.qed_valid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Case.Examples.closing_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Case.Examples.closing_valid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Case.Examples.first_decided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Case.Examples.first_decided

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Case.Examples.uncovered_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Case.Examples.uncovered_unbound

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Case.Examples.gapped_qed_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Case.Examples.gapped_qed_unbound

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Case.Examples.guard_branch_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Case.Examples.guard_branch_unbound

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Case.Examples.guard_qed_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Case.Examples.guard_qed_unbound

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Case.Examples.conclusion_branches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Case.Examples.conclusion_branches

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Case.Examples.conclusion_qed_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Case.Examples.conclusion_qed_unbound

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Case.Examples.dropped_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Case.Examples.dropped_unbound
