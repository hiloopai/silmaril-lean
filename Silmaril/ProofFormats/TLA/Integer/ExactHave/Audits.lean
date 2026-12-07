module

import Silmaril.ProofFormats.TLA.Integer.ExactHave.Examples
import Silmaril.ProofFormats.TLA.Integer.MixedHave.Examples
import Silmaril.Logic.Temporal.TLA.LeafScope.Thms

/-! Transitive axiom audit of the exact reading of an unnamed `HAVE` step (opt-in), of the
shared origin-parametrised `HAVE` cut, of the Lean-checked countervaluation of the stronger
cut, of the mixed unnamed and named `HAVE` proofs read under the composed policy
`LeafPolicy.had.or .namedHad` (`MixedHave.Examples`), and of the rules they use. -/

open Silmaril.ProofFormats.TLA
open Silmaril.Logic.Temporal.TLA

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Statement.valid_of_exactHave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Statement.valid_of_exactHave

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Statement.valid_of_haveCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Statement.valid_of_haveCut

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Statement.valid_of_namedHave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Statement.valid_of_namedHave

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.haveSequent_obligation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.haveSequent_obligation

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.haveContinuation_obligation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.haveContinuation_obligation

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Tree.valid_of_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Tree.valid_of_scoped

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Tree.valid_of_leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Tree.valid_of_leaves

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.not_valid_of_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.not_valid_of_model

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.not_valid_of_assignment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.not_valid_of_assignment

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Leaf.Scoped.not_valid_of_assignment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Leaf.Scoped.not_valid_of_assignment

/-- info: 'Silmaril.Logic.Temporal.TLA.LeafScope.ofName_ne_antecedent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeafScope.ofName_ne_antecedent

/-- info: 'Silmaril.ProofFormats.TLA.Integer.ExactHave.Examples.gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.ExactHave.Examples.gap

/-- info: 'Silmaril.ProofFormats.TLA.Integer.ExactHave.Examples.implication_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.ExactHave.Examples.implication_valid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.ExactHave.Examples.stronger_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.ExactHave.Examples.stronger_invalid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.ExactHave.Examples.stronger_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.ExactHave.Examples.stronger_unbound

/-- info: 'Silmaril.Logic.Temporal.TLA.LeafScope.reads_or' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LeafScope.reads_or

/-- info: 'Silmaril.Logic.Temporal.TLA.LeafScope.retained_or' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms LeafScope.retained_or

/-- info: 'Silmaril.Logic.Temporal.TLA.LeafScope.reads_had_or_namedHad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeafScope.reads_had_or_namedHad

/-- info: 'Silmaril.ProofFormats.TLA.Integer.MixedHave.Examples.consecutive_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.MixedHave.Examples.consecutive_gap

/-- info: 'Silmaril.ProofFormats.TLA.Integer.MixedHave.Examples.nested_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.MixedHave.Examples.nested_gap

/-- info: 'Silmaril.ProofFormats.TLA.Integer.MixedHave.Examples.consecutive_dependence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.MixedHave.Examples.consecutive_dependence

/-- info: 'Silmaril.ProofFormats.TLA.Integer.MixedHave.Examples.consecutive_obligations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.MixedHave.Examples.consecutive_obligations

/-- info: 'Silmaril.ProofFormats.TLA.Integer.MixedHave.Examples.nested_obligations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.MixedHave.Examples.nested_obligations

/-- info: 'Silmaril.ProofFormats.TLA.Integer.MixedHave.Examples.invalid_of_absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.MixedHave.Examples.invalid_of_absent

/-- info: 'Silmaril.ProofFormats.TLA.Integer.MixedHave.Examples.onlyUnnamed_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.MixedHave.Examples.onlyUnnamed_invalid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.MixedHave.Examples.unused_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.MixedHave.Examples.unused_invalid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.MixedHave.Examples.hidden_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.MixedHave.Examples.hidden_invalid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.MixedHave.Examples.usedOnly_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.MixedHave.Examples.usedOnly_invalid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.MixedHave.Examples.labelled_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.MixedHave.Examples.labelled_invalid
