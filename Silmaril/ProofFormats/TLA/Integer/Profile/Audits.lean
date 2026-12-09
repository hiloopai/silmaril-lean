module

import Silmaril.ProofFormats.TLA.Integer.Profile.Examples

/-! Transitive axiom audit of the `ScopedGap` leaf resolved by the shared proof front end
under the integer lowering profile. -/

open Silmaril.ProofFormats.TLA

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Profile.Examples.leaf_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Profile.Examples.leaf_valid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Profile.Examples.gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Profile.Examples.gap

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Profile.Examples.same_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Profile.Examples.same_leaf

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Profile.Examples.refutation_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Profile.Examples.refutation_checks

/-- info: 'Silmaril.ProofFormats.TLA.Integer.Profile.Examples.weaker_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.Profile.Examples.weaker_unbound
