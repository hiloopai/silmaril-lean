module

import Silmaril.ProofFormats.TLA.Integer.Examples

/-! Transitive axiom audit of the typed integer TLA+ encoding and its parsed example. -/

open Silmaril.Logic.Temporal.TLA.Smt
open Silmaril.ProofFormats.TLA

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.eval_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.eval_int

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.eval_bool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.eval_bool

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.has_of_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.has_of_domain

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.valid_of_unsat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.valid_of_unsat

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.mixedReduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.mixedReduction

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Input.valid_of_lrat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Input.valid_of_lrat

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Examples.integral_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Examples.integral_checks

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Examples.refutation_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Examples.refutation_checks

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Examples.gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Examples.gap

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Examples.erased_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Examples.erased_rejects

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Examples.weaker_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Examples.weaker_rejects

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Examples.widened_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Examples.widened_rejects
