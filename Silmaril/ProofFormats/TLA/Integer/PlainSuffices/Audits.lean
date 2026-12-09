module

import Silmaril.ProofFormats.TLA.Integer.PlainSuffices.Examples
import Silmaril.ProofFormats.TLA.Integer.NamedSuffices.Examples
import Silmaril.Logic.Temporal.TLA.LeafScope.Thms

/-! Transitive axiom audit of the `ScopedGap` proof whose unnamed `SUFFICES` has a plain `BY`
justification that uses `F`, read under `LeafScope.LeafPolicy.sufficient`, and of the shared
rules and the cut it uses; then of the named `SUFFICES F` proof of `NamedSuffices.Examples`,
whose name cites `F` in its justification only, and of the named cut. -/

open Silmaril.ProofFormats.TLA
open Silmaril.Logic.Temporal.TLA

/-- info: 'Silmaril.Logic.Temporal.TLA.LeafScope.mem_usableFacts_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeafScope.mem_usableFacts_plain

/-- info: 'Silmaril.Logic.Temporal.TLA.LeafScope.reads_byOnly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeafScope.reads_byOnly

/-- info: 'Silmaril.Logic.Temporal.TLA.LeafScope.reads_sufficient' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeafScope.reads_sufficient

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Leaf.Scoped.valid_of_obligation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Leaf.Scoped.valid_of_obligation

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Leaf.Scoped.Certificate.valid_of_lrat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Leaf.Scoped.Certificate.valid_of_lrat

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Tree.valid_of_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Tree.valid_of_scoped

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Proof.valid_of_scopedEvidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Proof.valid_of_scopedEvidence

/-- info: 'Silmaril.ProofFormats.TLA.Integer.PlainSuffices.Examples.gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.PlainSuffices.Examples.gap

/-- info: 'Silmaril.ProofFormats.TLA.Integer.PlainSuffices.Examples.evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.PlainSuffices.Examples.evidence

/-- info: 'Silmaril.ProofFormats.TLA.Integer.PlainSuffices.Examples.justification_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.PlainSuffices.Examples.justification_valid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.PlainSuffices.Examples.justification_usable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.PlainSuffices.Examples.justification_usable

/-- info: 'Silmaril.ProofFormats.TLA.Integer.PlainSuffices.Examples.justification_obligation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.PlainSuffices.Examples.justification_obligation

/-- info: 'Silmaril.ProofFormats.TLA.Integer.PlainSuffices.Examples.continuation_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.PlainSuffices.Examples.continuation_eq

/-- info: 'Silmaril.ProofFormats.TLA.Integer.PlainSuffices.Examples.same_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.PlainSuffices.Examples.same_statement

/-- info: 'Silmaril.ProofFormats.TLA.Integer.PlainSuffices.Examples.only_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.PlainSuffices.Examples.only_unbound

/-- info: 'Silmaril.ProofFormats.TLA.Integer.PlainSuffices.Examples.changed_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.PlainSuffices.Examples.changed_unbound

/-! ### Named `SUFFICES F` -/

/-- info: 'Silmaril.Logic.Temporal.TLA.LeafScope.names_namedSufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeafScope.names_namedSufficient

/-- info: 'Silmaril.Logic.Temporal.TLA.LeafScope.reads_namedSufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeafScope.reads_namedSufficient

/-- info: 'Silmaril.Logic.Temporal.TLA.LeafScope.mem_usableFacts_using' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeafScope.mem_usableFacts_using

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.namedAssuming_obligation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.namedAssuming_obligation

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Statement.valid_of_namedSuffices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Statement.valid_of_namedSuffices

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedSuffices.Examples.cited_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedSuffices.Examples.cited_statement

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedSuffices.Examples.cited_usable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedSuffices.Examples.cited_usable

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedSuffices.Examples.cited_obligations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedSuffices.Examples.cited_obligations

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedSuffices.Examples.cited_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedSuffices.Examples.cited_gap

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedSuffices.Examples.plain_obligations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedSuffices.Examples.plain_obligations

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedSuffices.Examples.plain_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedSuffices.Examples.plain_gap

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedSuffices.Examples.only_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedSuffices.Examples.only_invalid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedSuffices.Examples.usedOnly_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedSuffices.Examples.usedOnly_invalid
