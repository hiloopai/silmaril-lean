module

import Silmaril.ProofFormats.TLA.LeafScope.Examples

/-! Transitive axiom audit of the shared leaf scoping rules and their two-client example. -/

open Silmaril.Logic.Temporal.TLA
open Silmaril.ProofFormats.TLA

/-- info: 'Silmaril.Logic.Temporal.TLA.LeafScope.usable_only' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LeafScope.usable_only

/-- info: 'Silmaril.Logic.Temporal.TLA.LeafScope.names_hypothesis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeafScope.names_hypothesis

/-- info: 'Silmaril.Logic.Temporal.TLA.LeafScope.mem_usableFacts_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeafScope.mem_usableFacts_only

/-- info: 'Silmaril.Logic.Temporal.TLA.LeafScope.checkCitations_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeafScope.checkCitations_ok

/-- info: 'Silmaril.Logic.Temporal.TLA.LeafScope.mem_select_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeafScope.mem_select_only

/-- info: 'Silmaril.ProofFormats.TLA.LeafScope.Examples.leaf_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeafScope.Examples.leaf_valid

/-- info: 'Silmaril.ProofFormats.TLA.LeafScope.Examples.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeafScope.Examples.keep
