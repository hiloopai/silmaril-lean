module

import Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples
import Silmaril.ProofFormats.TLA.Integer.NamedSequentSuffices.Examples
import Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples
import Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples
import Silmaril.Logic.Temporal.TLA.LeafScope.Thms

/-! Transitive axiom audit of the `ScopedGap` proof whose unnamed `SUFFICES ASSUME H PROVE F`
uses the conditional in its justification and `H` in the rest of the block, read under
`LeafScope.LeafPolicy.sequent`, and of the shared rules and the cut it uses; then of the named
`SUFFICES ASSUME H PROVE F` proofs of `NamedSequentSuffices.Examples`, their named cut and their
Lean refutations; then of the list cut for `SUFFICES ASSUME H₁, …, Hₖ PROVE F` and the
two-assumption proofs of `SequentAssumptions.Examples`, their certificates and their Lean
refutations; then of the unnamed components cut and the proofs of `SequentComponents.Examples`,
their certificates, key checks and Lean refutations. -/

open Silmaril.ProofFormats.TLA
open Silmaril.Logic.Temporal.TLA

/-- info: 'Silmaril.Logic.Temporal.TLA.LeafScope.mem_usableFacts_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeafScope.mem_usableFacts_plain

/-- info: 'Silmaril.Logic.Temporal.TLA.LeafScope.not_names_assumed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeafScope.not_names_assumed

/-- info: 'Silmaril.Logic.Temporal.TLA.LeafScope.reads_sequent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeafScope.reads_sequent

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Statement.valid_of_sufficesSequent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Statement.valid_of_sufficesSequent

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Tree.valid_of_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Tree.valid_of_scoped

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Tree.valid_of_leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Tree.valid_of_leaves

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Proof.valid_of_scopedEvidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Proof.valid_of_scopedEvidence

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples.gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentSuffices.Examples.gap

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples.evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentSuffices.Examples.evidence

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples.decided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentSuffices.Examples.decided

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples.justification_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentSuffices.Examples.justification_valid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples.continuation_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentSuffices.Examples.continuation_valid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples.justification_usable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentSuffices.Examples.justification_usable

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples.justification_conditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentSuffices.Examples.justification_conditional

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples.continuation_usable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentSuffices.Examples.continuation_usable

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples.continuation_opens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentSuffices.Examples.continuation_opens

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples.same_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentSuffices.Examples.same_statement

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples.only_justification_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentSuffices.Examples.only_justification_unbound

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples.only_qed_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentSuffices.Examples.only_qed_unbound

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples.wrong_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentSuffices.Examples.wrong_unbound

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples.swapped_justification_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentSuffices.Examples.swapped_justification_unbound

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples.swapped_qed_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentSuffices.Examples.swapped_qed_unbound

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples.changed_justification_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentSuffices.Examples.changed_justification_unbound

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples.changed_qed_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentSuffices.Examples.changed_qed_unbound

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.namedAssumingSequent_obligation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.namedAssumingSequent_obligation

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.namedOpening_obligation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.namedOpening_obligation

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Statement.valid_of_namedSufficesSequent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Statement.valid_of_namedSufficesSequent

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedSequentSuffices.Examples.cited_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedSequentSuffices.Examples.cited_statement

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedSequentSuffices.Examples.cited_usable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedSequentSuffices.Examples.cited_usable

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedSequentSuffices.Examples.cited_meanings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedSequentSuffices.Examples.cited_meanings

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedSequentSuffices.Examples.meanings_differ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedSequentSuffices.Examples.meanings_differ

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedSequentSuffices.Examples.cited_obligations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedSequentSuffices.Examples.cited_obligations

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedSequentSuffices.Examples.cited_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedSequentSuffices.Examples.cited_gap

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedSequentSuffices.Examples.plain_obligations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedSequentSuffices.Examples.plain_obligations

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedSequentSuffices.Examples.plain_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedSequentSuffices.Examples.plain_gap

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedSequentSuffices.Examples.onlyJustification_admit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedSequentSuffices.Examples.onlyJustification_admit

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedSequentSuffices.Examples.counter_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedSequentSuffices.Examples.counter_sorted

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedSequentSuffices.Examples.counter_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedSequentSuffices.Examples.counter_sat

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedSequentSuffices.Examples.onlyJustification_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedSequentSuffices.Examples.onlyJustification_invalid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedSequentSuffices.Examples.onlyQed_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedSequentSuffices.Examples.onlyQed_invalid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.NamedSequentSuffices.Examples.usedOnly_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.NamedSequentSuffices.Examples.usedOnly_invalid

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Statement.valid_of_sequentCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Statement.valid_of_sequentCut

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.components_opens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.components_opens

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.combined_opens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.combined_opens

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Statement.valid_of_componentsCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Statement.valid_of_componentsCut

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Statement.valid_of_combinedCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Statement.valid_of_combinedCut

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.assumingSequents_obligation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.assumingSequents_obligation

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.assumingSequent_eq_assumingSequents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.assumingSequent_eq_assumingSequents

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.opening_eq_openingWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.opening_eq_openingWith

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples.same_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentAssumptions.Examples.same_statement

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples.tree_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentAssumptions.Examples.tree_shape

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples.decided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentAssumptions.Examples.decided

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples.scoped_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentAssumptions.Examples.scoped_eq

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples.justification_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentAssumptions.Examples.justification_scope

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples.continuation_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentAssumptions.Examples.continuation_scope

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples.cited_usable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentAssumptions.Examples.cited_usable

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples.cited_meanings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentAssumptions.Examples.cited_meanings

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples.scopes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentAssumptions.Examples.scopes

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples.justification_admit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentAssumptions.Examples.justification_admit

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples.continuation_admit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentAssumptions.Examples.continuation_admit

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples.justification_cnf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentAssumptions.Examples.justification_cnf

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples.continuation_cnf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentAssumptions.Examples.continuation_cnf

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples.integral_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentAssumptions.Examples.integral_checks

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples.justification_refutation_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentAssumptions.Examples.justification_refutation_checks

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples.continuation_refutation_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentAssumptions.Examples.continuation_refutation_checks

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples.justification_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentAssumptions.Examples.justification_valid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples.continuation_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentAssumptions.Examples.continuation_valid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples.gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentAssumptions.Examples.gap

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples.plain_obligations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentAssumptions.Examples.plain_obligations

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples.plain_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentAssumptions.Examples.plain_gap

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples.invalid_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentAssumptions.Examples.invalid_at

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples.missingSecond_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentAssumptions.Examples.missingSecond_invalid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples.missingFirst_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentAssumptions.Examples.missingFirst_invalid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples.justificationLower_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentAssumptions.Examples.justificationLower_invalid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples.justificationUpper_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentAssumptions.Examples.justificationUpper_invalid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples.leakFirst_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentAssumptions.Examples.leakFirst_invalid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples.leakSecond_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentAssumptions.Examples.leakSecond_invalid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples.onlyJustification_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentAssumptions.Examples.onlyJustification_invalid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples.onlyQed_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentAssumptions.Examples.onlyQed_invalid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples.usedOnly_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentAssumptions.Examples.usedOnly_invalid

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Statement.valid_of_sufficesComponents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Statement.valid_of_sufficesComponents

/-- info: 'Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Tree.sufficesComponents_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Smt.Integer.Steps.Tree.sufficesComponents_singleton

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.same_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.same_statement

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.keys

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.tree_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.tree_shape

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.decided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.decided

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.scoped_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.scoped_eq

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.justification_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.justification_scope

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.continuation_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.continuation_scope

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.usable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.usable

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.meanings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.meanings

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.scopes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.scopes

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.justification_obligation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.justification_obligation

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.obligation_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.obligation_ne

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.continuation_differs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.continuation_differs

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.justification_cnf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.justification_cnf

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.continuation_cnf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.continuation_cnf

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.integral_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.integral_checks

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.justification_refutation_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.justification_refutation_checks

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.continuation_refutation_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.continuation_refutation_checks

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.justification_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.justification_valid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.continuation_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.continuation_valid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.gap

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.twice_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.twice_keys

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.stable_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.stable_keys

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.missingSecond_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.missingSecond_shape

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.missingSecond_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.missingSecond_invalid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.missingFirst_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.missingFirst_invalid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.justificationLower_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.justificationLower_invalid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.justificationUpper_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.justificationUpper_invalid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.leakFirst_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.leakFirst_invalid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.leakSecond_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.leakSecond_invalid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.onlyJustification_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.onlyJustification_invalid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.onlyQed_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.onlyQed_invalid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.nestedOnly_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.nestedOnly_invalid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.sibling_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.sibling_invalid

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.reordered_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.reordered_shape

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.reordered_differs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.reordered_differs

/-- info: 'Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples.swapped_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Integer.SequentComponents.Examples.swapped_keys
