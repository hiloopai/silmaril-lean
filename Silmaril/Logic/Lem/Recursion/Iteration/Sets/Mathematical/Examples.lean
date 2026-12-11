module

public import Silmaril.Logic.Lem.Recursion.Iteration.Sets.Mathematical.Thms
public import Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Examples.Thms

/-! # The named recursive exports at two transformations of natural-number sets -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Iteration.Sets.Examples
open Library.Collections.Sets.Iteration.Examples
attribute [local irreducible] project value
noncomputable section
variable (isa : Bool) (dm : Bool)

abbrev naturals : Core.TyEnv 1 := fun _ => ⟨Nat, 0⟩
abbrev encode : Set Nat ≃ Carrier isa naturals := (elements isa naturals).symm

def input (f : Set Nat → Set Nat) : Carrier isa naturals → Carrier isa naturals :=
  (encode isa).arrowCongr (encode isa) f

theorem transform_input (f : Set Nat → Set Nat) : transform isa naturals (input isa f) = f :=
  ((encode isa).arrowCongr (encode isa)).symm_apply_apply f

private theorem elements_encode (x : Set Nat) : elements isa naturals (encode isa x) = x :=
  (encode isa).symm_apply_apply x

private theorem budget_eq (f : Set Nat → Set Nat) (n : Nat) (x : Set Nat) :
    (value isa .bounded).apply naturals dm n (input isa f) (encode isa x) =
      encode isa (Library.Collections.Sets.Iteration.bounded f n x) := by
  have h := bounded_eq isa naturals dm (input isa f) (encode isa x) n
  rw [transform_input, elements_encode] at h
  exact (elements isa naturals).eq_symm_apply.mpr h

/-- Double modulo five, starting with the singleton containing one. -/
theorem saturation_trace :
    (loop isa naturals dm (input isa twice)).Trace (encode isa {1}) (encode isa {1,2,3,4}) := by
  rw [trace_eq, transform_input, elements_encode, elements_encode]
  exact mod_five.2

theorem saturation_return :
    (value isa .unbounded).apply naturals dm (input isa twice) (encode isa {1}) = encode isa {1,2,3,4} :=
  unbounded_trace (saturation_trace isa dm)

theorem saturation_budget (j : Nat) :
    (value isa .bounded).apply naturals dm (3+j) (input isa twice) (encode isa {1}) = encode isa {1,2,3,4} :=
  (budget_eq isa dm twice (3+j) {1}).trans (congrArg (encode isa) (mod_five.1 j))

/-- The initially false strict-subset test of the Isabelle replacement returns the seed. -/
theorem differs_from_seed :
    (value true .unbounded).apply naturals dm (input true twice) (encode true {1}) ≠ encode true {1} := by
  rw [saturation_return]
  intro e
  simpa using congrArg (fun s => (2 : Nat) ∈ s) ((encode true).injective e)

/-- Adjoining zero and taking successors has no finite return from the empty set. -/
theorem no_return :
    ¬ (loop isa naturals dm (input isa advance)).Domain (encode isa ∅) := by
  rw [domain_eq, transform_input, elements_encode, growing.1]
  exact id

theorem divergent_budget (n : Nat) :
    (value isa .bounded).apply naturals dm n (input isa advance) (encode isa ∅) = encode isa (Set.Iio n) :=
  (budget_eq isa dm advance n ∅).trans (congrArg (encode isa) (stages n))

theorem divergent_value :
    (value isa .unbounded).apply naturals dm (input isa advance) (encode isa ∅) = encode isa ∅ := by
  apply (elements isa naturals).injective
  rw [unbounded_outside (no_return isa dm), fallback_eq, elements_encode]
  exact (carriers isa).empty_eq (target isa) none naturals

end
end Silmaril.Logic.Lem.Recursion.Iteration.Sets.Examples
