module

public import Silmaril.SSA.HavocAllocation.Finite.Defs
public import Silmaril.SSA.Krishnaswami.Conc.Sound.Thms
public import Silmaril.SSA.Krishnaswami.Std.EqPool.Thms
import Silmaril.Proofs.SSA.HavocAllocation.Finite

/-! # Finite semantic consequences of a single standard concurrent derivation -/

public section

namespace SSA.HavocAllocation

open Ref SSA.Std

variable {A : Type} [DecidableEq A] [Infinite A]

local notation "T" => thr A
local notation "J" => CJudg (thr A) (eff A)
local notation "D" => CDer (specs A) (eff A) (ax A)

variable {j : CJudg (thr A) (eff A)}

/-- The list in `finite_laws` uses genuine derivations. -/
theorem Direct.der (h : Direct j) : D j := by
  cases j <;> first | exact h.elim | obtain ⟨law, ⟨_, hs⟩, ⟨_, ht⟩⟩ := h
  exact .law' law hs ht

/-- One finite list of typed law instances suffices for the meaning
of the derived judgment at all its inputs. Standard validity discharges
typing premises even when they use inner effect transfer. -/
theorem finite_laws (h : D j) :
    ∃ xs : List J, (∀ i ∈ xs, Direct i) ∧
      ∀ E : Bool → EqSem T, (∀ i ∈ xs, i.Sem E (effSem A)) → j.Sem E (effSem A) :=
  Proofs.finite_laws h

/-- A separating family of interpretations can depend on a bound on
the names in the law contexts. This bounds neither the heap predicates
in those laws nor the input parts of the derived judgment. -/
theorem bounded_contexts (h : D j) :
    ∃ n : ℕ, ∀ E : Bool → EqSem T,
      (∀ i : J, Direct i → (∀ γ : (model A).env i.ctx, (Nom.supp (𝔸 := A) γ).card ≤ n) →
        i.Sem E (effSem A)) → j.Sem E (effSem A) :=
  Proofs.bounded_contexts h

end SSA.HavocAllocation
