module

import Silmaril.Cerberus.Bmc.GuardedSmt.Thms
import Silmaril.Logic.Smt.FiniteGuarded.Tests

/-! Axiom audit of the evaluator, downstream adapter, and script regressions. -/

/-- info: 'Silmaril.Logic.Smt.FiniteGuarded.eval_baseTerms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Logic.Smt.FiniteGuarded.eval_baseTerms

/-- info: 'Silmaril.Logic.Smt.FiniteGuarded.eval_stages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Logic.Smt.FiniteGuarded.eval_stages

/-- info: 'Silmaril.Logic.Smt.FiniteGuarded.eval_warshall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Logic.Smt.FiniteGuarded.eval_warshall

/-- info: 'Silmaril.Cerberus.Bmc.GuardedSmt.eval_iff_transGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Cerberus.Bmc.GuardedSmt.eval_iff_transGen

/-- info: 'Silmaril.Logic.Smt.FiniteGuarded.Tests.chain_active_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Logic.Smt.FiniteGuarded.Tests.chain_active_sat

/-- info: 'Silmaril.Logic.Smt.FiniteGuarded.Tests.chain_inactive_unsat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Logic.Smt.FiniteGuarded.Tests.chain_inactive_unsat
