module

import Silmaril.ProofFormats.TLA.Integer.ExactHave.Examples
import Silmaril.Logic.Temporal.TLA.LeafScope.Thms

/-! Transitive axiom audit of the exact reading of an unnamed `HAVE` step (opt-in), of the
shared origin-parametrised `HAVE` cut, of the Lean-checked countervaluation of the stronger
cut, and of the rules they use. -/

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
