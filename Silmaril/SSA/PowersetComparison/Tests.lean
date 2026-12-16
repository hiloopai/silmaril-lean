module

import Silmaril.SSA.PowersetComparison.Thms

/-! Public clients of the powerset comparisons for Neel Krishnaswami's λ_lab. -/

namespace Silmaril.SSA.PowersetComparison.Client

open _root_.SSA AssertionPowerset

example : ∃ t : AssertionCompleteness.Schema.Template,
    ¬ REPred (Enumeration.Valid t (fun w => w.spec.Valid)) := by
  obtain ⟨t, _, h⟩ := Enumeration.not_enumerable
  exact ⟨t, h _ Enumeration.numeric_valid⟩

example (n : Bool) : AssertionCompleteness.fragment False (fun _ => True) (Bit.code n) :=
  ⟨trivial, trivial, trivial⟩

example : ¬ Bit.data.spec.Proves (HeapTheory.Law Bit.data) false
    (Bit.code false) (Bit.code true) Bit.pre Bit.post :=
  Bit.counterexample.2.2

example : AssertionCompleteness.unitActions UnitAction.twice :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, trivial⟩

example (c : Beh UnitAction.State Unit) (h : (UnitAction.spec c).Valid) :
    (UnitAction.spec c).Equivalent UnitAction.once UnitAction.twice
      (fun _ _ => {SepAlg.emp}) (fun _ _ => {SepAlg.emp}) :=
  UnitAction.equivalent c h

example (R : ℕ → ℕ → Set UnitAction.State) (x : ℕ) (w : UnitAction.State) :
    (Logical.spec R).run Logical.guess .unit x w =
      Silmaril.Relational.UB.Catastrophic.defined {p | p.2 = w ∧ w ∈ R x p.1} := by
  rw [Logical.represents, Ghost.relate_eq]

end Silmaril.SSA.PowersetComparison.Client
