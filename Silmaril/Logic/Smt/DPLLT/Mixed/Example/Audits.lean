module

import Silmaril.Logic.Smt.DPLLT.Mixed.Example.Thms

/-! Transitive axiom audit of the mixed Boolean/linear integer example and its seam. -/

open Silmaril.Logic.Smt.DPLLT

/-- info: 'Silmaril.Logic.Smt.DPLLT.Mixed.Example.clausal_unsat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mixed.Example.clausal_unsat

/-- info: 'Silmaril.Logic.Smt.DPLLT.Mixed.Example.integral_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mixed.Example.integral_checks

/-- info: 'Silmaril.Logic.Smt.DPLLT.Mixed.Example.refutation_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mixed.Example.refutation_checks

/-- info: 'Silmaril.Logic.Smt.DPLLT.Mixed.Example.erased_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mixed.Example.erased_rejects

/-- info: 'Silmaril.Logic.Smt.DPLLT.Mixed.Example.weaker_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mixed.Example.weaker_rejects

/-- info: 'Silmaril.Logic.Smt.DPLLT.Mixed.Example.boolean_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mixed.Example.boolean_rejects

/-- info: 'Silmaril.Logic.Smt.DPLLT.Mixed.Example.problem_unsat_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mixed.Example.problem_unsat_of_checks

/-- info: 'Silmaril.Logic.Smt.DPLLT.Mixed.Example.problem_unsat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mixed.Example.problem_unsat

/-- info: 'Silmaril.Logic.Smt.DPLLT.Mixed.Example.problem_unsat_of_candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mixed.Example.problem_unsat_of_candidate

/-- info: 'Silmaril.Logic.Smt.DPLLT.Mixed.Example.direct_cnf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mixed.Example.direct_cnf

/-- info: 'Silmaril.Logic.Smt.DPLLT.Mixed.Example.direct_atoms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mixed.Example.direct_atoms

/-- info: 'Silmaril.Logic.Smt.DPLLT.Mixed.Example.direct_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mixed.Example.direct_rejects

/-- info: 'Silmaril.Logic.Smt.DPLLT.Mixed.Example.changed_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mixed.Example.changed_rejects

/-- info: 'Silmaril.Logic.Smt.DPLLT.Mixed.clausifiedReduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mixed.clausifiedReduction

/-- info: 'Silmaril.Logic.Smt.DPLLT.Clausification.unsat_of_faithful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Clausification.unsat_of_faithful

/-- info: 'Silmaril.Logic.Smt.DPLLT.Clausification.skeleton_faithful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Clausification.skeleton_faithful

/-- info: 'Silmaril.Logic.Smt.DPLLT.Clausification.Direct.encode_faithful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Clausification.Direct.encode_faithful

/-- info: 'Silmaril.Logic.Smt.DPLLT.Clausification.Direct.Candidate.faithful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Clausification.Direct.Candidate.faithful

/-- info: 'Silmaril.Logic.Smt.DPLLT.Clausification.Direct.encode_dimacs_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Clausification.Direct.encode_dimacs_roundtrip

/-- info: 'Silmaril.Logic.Smt.DPLLT.Clausification.Direct.unsatReduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Clausification.Direct.unsatReduction

/-- info: 'Silmaril.Logic.Smt.DPLLT.Clausification.AtomTest.structural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Clausification.AtomTest.structural

/-- info: 'Silmaril.Logic.Smt.Uflia.Term.same_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Logic.Smt.Uflia.Term.same_sound

/-- info: 'Silmaril.Logic.Smt.DPLLT.Arith.checkClause_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Arith.checkClause_sound

/-- info: 'Silmaril.Logic.Smt.DPLLT.Arith.checker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Arith.checker

/-- info: 'Silmaril.Logic.Smt.DPLLT.Mixed.clausalReduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mixed.clausalReduction

/-- info: 'Silmaril.Logic.Smt.DPLLT.Mixed.sourceReduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mixed.sourceReduction

/-- info: 'Silmaril.Logic.Smt.DPLLT.Mixed.checker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mixed.checker

/-- info: 'Silmaril.Logic.SoundChecker.sum' does not depend on any axioms -/
#guard_msgs in
#print axioms Silmaril.Logic.SoundChecker.sum
