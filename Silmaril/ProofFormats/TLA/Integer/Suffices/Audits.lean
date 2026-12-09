module

import Silmaril.ProofFormats.TLA.Integer.Suffices.Examples

/-! Transitive axiom audit of the `ScopedGap` proof with an unnamed `SUFFICES`, resolved by the
shared proof front end under the integer lowering profile, and of the `SUFFICES` cut it uses. -/

open Silmaril.ProofFormats.TLA
open Silmaril.Logic.Temporal.TLA

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Statement.valid_of_suffices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Statement.valid_of_suffices

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Tree.valid_of_leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Tree.valid_of_leaves

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Suffices.Examples.gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Suffices.Examples.gap

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Suffices.Examples.justification_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Suffices.Examples.justification_valid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Suffices.Examples.continuation_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Suffices.Examples.continuation_valid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Suffices.Examples.continuation_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Suffices.Examples.continuation_eq

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Suffices.Examples.justification_obligation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Suffices.Examples.justification_obligation

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Suffices.Examples.same_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Suffices.Examples.same_statement

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Suffices.Examples.goal_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Suffices.Examples.goal_unbound

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Suffices.Examples.changed_continuation_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Suffices.Examples.changed_continuation_unbound

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Suffices.Examples.uncited_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Suffices.Examples.uncited_unbound
