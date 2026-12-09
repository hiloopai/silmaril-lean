module

import Silmaril.ProofFormats.TLA.Integer.Leaf.Examples

/-! Transitive axiom audit of the scoped `BY ONLY` leaf seam and its parsed example. -/

open Silmaril.Logic.Temporal.TLA.Smt
open Silmaril.ProofFormats.TLA

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Leaf.ByOnly.valid_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Leaf.ByOnly.valid_statement

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Leaf.ByOnly.valid_of_obligation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Leaf.ByOnly.valid_of_obligation

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Leaf.ByOnly.obligation_of_admit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Leaf.ByOnly.obligation_of_admit

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Leaf.mixedReduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Leaf.mixedReduction

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Leaf.Certificate.valid_of_lrat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Leaf.Certificate.valid_of_lrat

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Leaf.Examples.leaf_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Leaf.Examples.leaf_valid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Leaf.Examples.gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Leaf.Examples.gap

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Leaf.Examples.erased_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Leaf.Examples.erased_rejects

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Leaf.Examples.weaker_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Leaf.Examples.weaker_unbound

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Leaf.Examples.widened_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Leaf.Examples.widened_unbound

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Leaf.Examples.widened_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Leaf.Examples.widened_rejects

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Leaf.Examples.unscoped_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Leaf.Examples.unscoped_unbound

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Leaf.Examples.integralGap_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Leaf.Examples.integralGap_unbound
