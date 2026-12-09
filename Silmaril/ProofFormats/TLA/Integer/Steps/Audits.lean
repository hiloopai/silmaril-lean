module

import Silmaril.ProofFormats.TLA.Integer.Steps.Examples

/-! Transitive axiom audit of the structured `ScopedGap` proof resolved by the shared proof
front end under the integer lowering profile, and of the cut rule it uses. -/

open Silmaril.ProofFormats.TLA
open Silmaril.Logic.Temporal.TLA

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Tree.valid_of_leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Tree.valid_of_leaves

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Proof.valid_of_evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Proof.valid_of_evidence

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Steps.Examples.gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Steps.Examples.gap

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Steps.Examples.step_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Steps.Examples.step_valid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Steps.Examples.qed_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Steps.Examples.qed_valid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Steps.Examples.same_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Steps.Examples.same_statement

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Steps.Examples.uncited_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Steps.Examples.uncited_unbound

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Steps.Examples.changed_step_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Steps.Examples.changed_step_unbound

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Steps.Examples.changed_qed_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Steps.Examples.changed_qed_unbound
