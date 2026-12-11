module

public import Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Linked.Thms
public import Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Examples.Thms

/-! # Termination and divergence at the two linked exports -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Linked
open Core Recursion.Iteration.Sets
noncomputable section

variable (isa : Bool) (δ : TyEnv 1) (dm : Bool)

def lift (u : Set (δ 0).carrier → Set (δ 0).carrier) : Carrier isa δ → Carrier isa δ :=
  (view isa δ).symm ∘ u ∘ view isa δ

theorem transform_lift (u : Set (δ 0).carrier → Set (δ 0).carrier) :
    transform isa δ (lift isa δ u) = u := by
  funext x
  exact ((view isa δ).apply_symm_apply _).trans (congrArg u ((view isa δ).apply_symm_apply x))

abbrev nats : TyEnv 1 := fun _ => ⟨Nat, 0⟩
def grow := lift isa nats Examples.advance
def double := lift isa nats Examples.twice
def seed (s : Set Nat) := (view isa nats).symm s

theorem seed_view (s : Set Nat) : view isa nats (seed isa s) = s :=
  (view isa nats).apply_symm_apply s

theorem bounded_double (j : Nat) :
    view isa nats ((value isa .bounded).apply nats dm (3+j) (double isa) (seed isa {1})) =
      ({1,2,3,4} : Set Nat) := by
  erw [bounded_view isa nats dm (double isa) (3+j) (seed isa {1}), seed_view, double, transform_lift isa nats Examples.twice]
  exact Examples.mod_five.1 j

theorem returns_double :
    (loop isa nats dm (double isa)).Domain (seed isa {1}) ∧
      view isa nats ((value isa .unbounded).apply nats dm (double isa) (seed isa {1})) =
        ({1,2,3,4} : Set Nat) := by
  apply on_return
  rw [seed_view, double, transform_lift isa nats Examples.twice]
  exact Examples.mod_five.2

theorem moves_seed :
    (value isa .unbounded).apply nats dm (double isa) (seed isa {1}) ≠ seed isa {1} := by
  intro eq
  have h := (returns_double isa dm).2; rw [eq, seed_view] at h
  have bad : (2 : Nat) ∈ ({1} : Set Nat) := h.symm ▸ (by simp); simp at bad

theorem perpetual :
    ¬ (loop isa nats dm (grow isa)).Domain (seed isa ∅) := by
  rw [termination, seed_view, grow, transform_lift isa nats Examples.advance]
  change ¬(unbounded Examples.advance ∅).Dom
  rw [Examples.growing.1]; exact id

theorem total_divergent :
    view isa nats ((value isa .unbounded).apply nats dm (grow isa) (seed isa ∅)) = ∅ ∧
      least Examples.advance ∅ = Set.univ := by
  rw [unbounded_outside (perpetual isa dm), fallback_view]
  exact ⟨rfl, Examples.growing.2⟩

end
end Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Linked
