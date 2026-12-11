module

public import Silmaril.Logic.Isabelle.Logics.ILL.Resources.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.ILL

open Silmaril.Logic.Isabelle.Logics.ILL
open Silmaril.Logic.Separation (Resource Assertion BaseSentence)

theorem assertion_denote (m : Model) (a : Formula) :
    (assertion a).denote m = denote m a := by
  induction a <;> simp [assertion, Assertion.denote, denote, *]

theorem antecedent_denote (m : Model) (g : Context) :
    (antecedent g).denote m = pack m g := by
  induction g <;> simp [antecedent, Assertion.denote, pack, assertion_denote, *]

theorem sat_iff (m : Model) (j : Judgment) :
    sat m j ↔ ∀ s ∈ obligations j, s.Satisfies m := by
  cases j <;> simp [sat, obligations, BaseSentence.Satisfies, antecedent_denote, assertion_denote,
    Assertion.denote]

theorem no_resource_model (m : Model) : ¬ sat m (.seq [] .zero) := by
  intro h
  exact h (show m.resource.unit ∈ {m.resource.unit} from rfl)

theorem token_counterexamples :
    ¬ sat tokens (.seq [.atom 1] (.tens (.atom 1) (.atom 1))) ∧
    ¬ sat tokens (.seq [.atom 1, .atom 1] (.atom 1)) := by
  constructor
  · intro h
    obtain ⟨a, b, hab, rfl, rfl⟩ := h (a := (1 : ℕ)) ⟨(1 : ℕ), (0 : ℕ), rfl, rfl, rfl⟩
    exact Nat.noConfusion (Nat.succ.inj hab)
  · intro h
    have hh : (2 : ℕ) = 1 := h (a := (2 : ℕ))
      ⟨(1 : ℕ), (1 : ℕ), rfl, rfl, (1 : ℕ), (0 : ℕ), rfl, rfl, rfl⟩
    omega

end Silmaril.Proofs.Logic.Isabelle.Logics.ILL
