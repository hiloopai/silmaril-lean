module

public import Silmaril.SSA.CallSpec.Defs
public import Silmaril.Logic.Hoare.CallSpec.Thms

/-! # Exact pure and one-reply calls in Neel Krishnaswami's λ_iter -/

public section

namespace Silmaril.SSA.CallSpec

open Logic.Hoare Semantics.CallSpec

variable {A B : Type} (f : A → B) (replies : Set A)

theorem select_applyArg : (select (model f replies)).code applyArg = f := by
  funext a
  simp [select, applyArg, SSA.Interp.interpP, model]

/-- Pure calls neither use nor constrain the environment's reply set. -/
theorem applyArg_total_iff (s : Spec A B) :
    Typed.TotalCorrectness ((select (model f replies)).logic Logic.Hoare.CallSpec.execution.logic)
      (i := .base .arg) (o := .base .result) {a | s.pre a} applyArg s.post ↔ s.Holds f := by
  exact (Logic.Hoare.CallSpec.selected_iff (select (model f replies)) applyArg s).trans
    (iff_of_eq (congrArg s.Holds (select_applyArg f replies)))

/-- Both directions matter. Every allowed reply is possible, and the
result cannot come from a different read. -/
theorem mem_outcomes (a : A) (b : B) :
    (a, b) ∈ outcomes f replies ↔ a ∈ replies ∧ b = f a := by
  change (∃ r : A, (∃ u : Unit, u = () ∧ r ∈ replies) ∧
    ∃ x : A, x = r ∧ ∃ y : B, (∃ z : A, z = r ∧ y = f z) ∧ (a, b) = (x, y)) ↔ _
  simp

theorem outcomes_nonempty_iff : (outcomes f replies).Nonempty ↔ replies.Nonempty :=
  ⟨fun ⟨⟨a, b⟩, h⟩ => ⟨a, ((mem_outcomes f replies a b).mp h).1⟩,
    fun ⟨a, h⟩ => ⟨(a, f a), (mem_outcomes f replies a _).mpr ⟨h, rfl⟩⟩⟩

theorem outcomes_spec_iff (s : Spec A B) :
    (∀ a b, (a, b) ∈ outcomes f {x | s.pre x} → s.post a b) ↔ s.Holds f := by
  simp only [mem_outcomes, Set.mem_ofPred_eq, Spec.Holds]
  exact ⟨fun h a p => h a _ ⟨p, rfl⟩, fun h a _ ⟨p, e⟩ => e.symm ▸ h a p⟩

end Silmaril.SSA.CallSpec
