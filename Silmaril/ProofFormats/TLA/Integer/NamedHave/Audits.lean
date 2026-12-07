module

import Silmaril.ProofFormats.TLA.Integer.NamedHave.Examples
import Silmaril.ProofFormats.TLA.Integer.NamedHave.Plain.Examples
import Silmaril.Logic.Temporal.TLA.LeafScope.Thms

/-! Transitive axiom audit of the named `HAVE` proofs of `ScopedGap` resolved by the shared
proof front end under the integer lowering profile, including the plain-`BY` continuations
read under `LeafPolicy.namedHad` (`NamedHave.Plain.Examples`), and of the rules they use. -/

open Silmaril.ProofFormats.TLA
open Silmaril.Logic.Temporal.TLA

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Statement.valid_of_namedHave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Statement.valid_of_namedHave

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.sequencing_obligation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.sequencing_obligation

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.naming_obligation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.naming_obligation

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Tree.valid_of_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Tree.valid_of_scoped

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Tree.valid_of_leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Tree.valid_of_leaves

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedHave.Examples.gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedHave.Examples.gap

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedHave.Examples.exact_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedHave.Examples.exact_gap

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedHave.Examples.implication_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedHave.Examples.implication_valid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedHave.Examples.justification_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedHave.Examples.justification_valid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedHave.Examples.stronger_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedHave.Examples.stronger_unbound

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedHave.Examples.only_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedHave.Examples.only_unbound

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedHave.Examples.wrong_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedHave.Examples.wrong_unbound

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedHave.Examples.changed_justification_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedHave.Examples.changed_justification_unbound

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedHave.Examples.unnamed_certificate_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedHave.Examples.unnamed_certificate_unbound

/-- info: 'Silmaril.Logic.Temporal.TLA.LeafScope.names_namedHad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeafScope.names_namedHad

/-- info: 'Silmaril.Logic.Temporal.TLA.LeafScope.reads_namedHad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeafScope.reads_namedHad

/-- info: 'Silmaril.Logic.Temporal.TLA.LeafScope.retained_eq_some' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms LeafScope.retained_eq_some

/-- info: 'Silmaril.Logic.Temporal.TLA.LeafScope.mem_useCitations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeafScope.mem_useCitations

/-- info: 'Silmaril.Logic.Temporal.TLA.LeafScope.useCitations_eq_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeafScope.useCitations_eq_nil

/-- info: 'Silmaril.Logic.Temporal.TLA.LeafScope.useCitations_earlier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeafScope.useCitations_earlier

/-- info: 'Silmaril.Logic.Temporal.TLA.LeafScope.mem_usableFacts_using' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeafScope.mem_usableFacts_using

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.namedHaving_obligation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.namedHaving_obligation

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Statement.valid_of_namedHad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Statement.valid_of_namedHad

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedHave.Plain.Examples.cited_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedHave.Plain.Examples.cited_gap

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedHave.Plain.Examples.used_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedHave.Plain.Examples.used_gap

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedHave.Plain.Examples.absent_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedHave.Plain.Examples.absent_invalid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedHave.Plain.Examples.absent_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedHave.Plain.Examples.absent_unbound

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedHave.Plain.Examples.cited_obligations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedHave.Plain.Examples.cited_obligations

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedHave.Plain.Examples.used_obligations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedHave.Plain.Examples.used_obligations

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedHave.Plain.Examples.hidden_obligations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedHave.Plain.Examples.hidden_obligations

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedHave.Plain.Examples.used_only_obligations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedHave.Plain.Examples.used_only_obligations
