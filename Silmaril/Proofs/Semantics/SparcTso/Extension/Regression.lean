module

import Silmaril.Semantics.SparcTso.Extension.Thms
import Silmaril.Semantics.SparcTso.Axioms.Thms

/-! Regressions for Prop. 2.4 and Cor. 2.5 of arXiv:1711.00931v4 and their axiom audit. -/

namespace SparcTsoExtensionRegression

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.StrictOrderExtension

/-- Cor. 2.5 applies to the gap witness: its fork order extends to a total order. -/
example (σ : Unit → Option ℕ) :
    ∃ T', TsoConsistent Prop24Gap.pomset T' σ ∧
      (∀ x y, Prop24Gap.pomset.lt x y → T' x y) ∧ Total T' :=
  exists_total_tsoConsistent (Prop24Gap.tso σ)

/-- … and so does the §2.2 example of #7719, as `TsoConsistentSome`. -/
example : ∃ T', TsoConsistentSome Example22.pomset T' ∧
    (∀ x y, Example22.rankTso x < Example22.rankTso y → T' x y) ∧ Total T' :=
  cor_2_5 Example22.programOrder ⟨fun _ => none, Example22.tso _⟩

/-- In the gap witness, orienting the pair the other way is also TSO-consistent. -/
example (σ : Unit → Option ℕ) :
    TsoConsistent Prop24Gap.pomset (extend Prop24Gap.pomset Prop24Gap.pomset.lt 2 1) σ :=
  prop_2_4 (Prop24Gap.tso σ) ⟨Prop24Gap.incomparable.2, Prop24Gap.incomparable.1⟩
    (Or.inl ⟨0, 0, (Prop24Gap.isMaxWriteBelow_iff 2 (by decide) 0).2 rfl,
      (Prop24Gap.isMaxWriteBelow_iff 1 (by decide) 0).2 rfl, Or.inl rfl⟩)

/-- info: 'Silmaril.Semantics.SparcTso.extend_iff_transGen' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms extend_iff_transGen

/-- info: 'Silmaril.Semantics.SparcTso.TsoConsistent.extend' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms TsoConsistent.extend

/-- info: 'Silmaril.Semantics.SparcTso.writesBelowBefore_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms writesBelowBefore_or

/-- info: 'Silmaril.Semantics.SparcTso.prop_2_4' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms prop_2_4

/-- info: 'Silmaril.Semantics.SparcTso.prop_2_4_literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_2_4_literal

/-- info: 'Silmaril.Semantics.SparcTso.prop_2_4_literal_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prop_2_4_literal_of_finite

/-- info: 'Silmaril.Semantics.SparcTso.exists_total_tsoConsistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_total_tsoConsistent

/-- info: 'Silmaril.Semantics.SparcTso.cor_2_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cor_2_5

/-- info: 'Silmaril.Semantics.SparcTso.Prop24Infinite.literal_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Prop24Infinite.literal_fails

/-- info: 'Silmaril.Semantics.SparcTso.Prop24Gap.not_hyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Prop24Gap.not_hyp

/-- info: 'Silmaril.Semantics.SparcTso.Prop24Gap.tso_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Prop24Gap.tso_extend

/-- info: 'Silmaril.Semantics.SparcTso.Prop24Strict.not_tso_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Prop24Strict.not_tso_extend

/-- info: 'Silmaril.Semantics.StrictOrderExtension.exists_total_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_total_extension

end SparcTsoExtensionRegression
