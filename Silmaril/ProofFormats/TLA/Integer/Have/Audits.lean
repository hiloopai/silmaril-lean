module

import Silmaril.ProofFormats.TLA.Integer.Have.Examples
import Silmaril.Logic.Temporal.TLA.LeafScope.Thms

/-! Transitive axiom audit of the unnamed `HAVE` proof of `ScopedGap` resolved by the shared proof
front end under the integer lowering profile, and of the rules it uses. -/

open Silmaril.ProofFormats.TLA
open Silmaril.Logic.Temporal.TLA

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Statement.valid_of_have' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Statement.valid_of_have

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.implication_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.implication_some

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Tree.valid_of_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Tree.valid_of_scoped

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Tree.valid_of_leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Tree.valid_of_leaves

/-- info: 'Silmaril.Logic.Temporal.TLA.LeafScope.names_antecedent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeafScope.names_antecedent

/-- info: 'Silmaril.Logic.Temporal.TLA.LeafScope.not_names_had' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeafScope.not_names_had

/-- info: 'Silmaril.Logic.Temporal.TLA.LeafScope.mem_usableFacts_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeafScope.mem_usableFacts_plain

/-- info: 'Silmaril.Logic.Temporal.TLA.LeafScope.reads_had' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeafScope.reads_had

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Have.Examples.gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Have.Examples.gap

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Have.Examples.implication_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Have.Examples.implication_valid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Have.Examples.justification_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Have.Examples.justification_valid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Have.Examples.continuation_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Have.Examples.continuation_valid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Have.Examples.qed_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Have.Examples.qed_valid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Have.Examples.implication_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Have.Examples.implication_isSome

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Have.Examples.only_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Have.Examples.only_unbound

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Have.Examples.changed_justification_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Have.Examples.changed_justification_unbound

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Have.Examples.changed_continuation_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Have.Examples.changed_continuation_unbound
