module

import Silmaril.Logic.Smt.NelsonOppen
import Silmaril.Logic.Smt.NelsonOppen.Arrangement.Audits
import Silmaril.Logic.Smt.NelsonOppen.Classic.Audits
import Silmaril.Logic.Smt.NelsonOppen.Composition.Audits
import Silmaril.Logic.Smt.NelsonOppen.Properties.Audits
import Silmaril.Logic.Smt.NelsonOppen.Purification.Audits
import Silmaril.Logic.Smt.NelsonOppen.Purification.CompatibilityAudits
import Silmaril.Logic.Smt.NelsonOppen.Search.Audits
import Silmaril.Logic.Smt.NelsonOppen.Search.Mixed.Audits
import Silmaril.Logic.Smt.NelsonOppen.StableInfinite.Audits
import Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.Audits
import Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.Refutation.Audits

/-! # Guarded axiom audit for Nelson–Oppen -/

/-- info: 'Silmaril.Logic.Smt.NelsonOppen.eval_transport' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Logic.Smt.NelsonOppen.eval_transport

/-- info: 'Silmaril.Logic.Smt.NelsonOppen.formula_holds_transport' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Logic.Smt.NelsonOppen.formula_holds_transport

/-- info: 'Silmaril.Logic.Smt.NelsonOppen.sentence_holds_transport' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Logic.Smt.NelsonOppen.sentence_holds_transport

/-- info: 'Silmaril.Logic.Smt.NelsonOppen.models_transport_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Logic.Smt.NelsonOppen.models_transport_iff

/-- info: 'Silmaril.Logic.Smt.NelsonOppen.reduct_glue_inl' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Logic.Smt.NelsonOppen.reduct_glue_inl

/-- info: 'Silmaril.Logic.Smt.NelsonOppen.reduct_glue_inr' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Logic.Smt.NelsonOppen.reduct_glue_inr

/-- info: 'Silmaril.Logic.Smt.NelsonOppen.formula_holds_glue_inl' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Logic.Smt.NelsonOppen.formula_holds_glue_inl

/-- info: 'Silmaril.Logic.Smt.NelsonOppen.formula_holds_glue_inr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Logic.Smt.NelsonOppen.formula_holds_glue_inr

/-- info: 'Silmaril.Logic.Smt.NelsonOppen.sentence_holds_glue_inl' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Logic.Smt.NelsonOppen.sentence_holds_glue_inl

/-- info: 'Silmaril.Logic.Smt.NelsonOppen.sentence_holds_glue_inr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Logic.Smt.NelsonOppen.sentence_holds_glue_inr

/-- info: 'Silmaril.Logic.Smt.NelsonOppen.models_glue_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Logic.Smt.NelsonOppen.models_glue_iff

/-- info: 'Silmaril.Logic.Smt.NelsonOppen.exists_equiv_align' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Logic.Smt.NelsonOppen.exists_equiv_align

/-- info: 'Silmaril.Logic.Smt.NelsonOppen.purificationReduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Logic.Smt.NelsonOppen.purificationReduction

/-- info: 'Silmaril.Logic.Smt.NelsonOppen.scopedArrangementReduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Logic.Smt.NelsonOppen.scopedArrangementReduction

/-- info: 'Silmaril.Logic.Smt.NelsonOppen.scopedArrangementReduction_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Logic.Smt.NelsonOppen.scopedArrangementReduction_complete

/-- info: 'Silmaril.Logic.Smt.NelsonOppen.mixedRefutationChecker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Logic.Smt.NelsonOppen.mixedRefutationChecker

/-- info: 'Silmaril.Logic.Smt.NelsonOppen.Properties.renameFormula_quantifierFree' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Logic.Smt.NelsonOppen.Properties.renameFormula_quantifierFree

/-- info: 'Silmaril.Logic.Smt.NelsonOppen.Properties.arrangement_quantifierFree' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Logic.Smt.NelsonOppen.Properties.arrangement_quantifierFree

/-- info: 'Silmaril.Logic.Smt.NelsonOppen.Properties.Query.holds_arrangement' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Logic.Smt.NelsonOppen.Properties.Query.holds_arrangement

/-- info: 'Silmaril.Logic.Smt.NelsonOppen.Properties.StronglyPolite.ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Silmaril.Logic.Smt.NelsonOppen.Properties.StronglyPolite.ordinary
