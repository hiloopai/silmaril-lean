module

public import Silmaril.SSA.LocalDivergence.Relay.Snapshot.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Relay.Snapshot

/-!
# Preserving existential observations with a budget

One capacity suffices for a finite prefix and its diverging continuation.
The choice can depend on the observation. No bound on branching is required.
The statements use Neel Krishnaswami's systems and observations. See
NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay.Snapshot

variable {S T : Type*} {U : Sys S} {V : Sys T} {budget : S → Option Nat}
  {R : Nat → S → T → Prop} (h : Snapshot U V budget R) {s s' : S} {t : T} {k : Nat}

include h

/-- The last budget in a finite run bounds every earlier one. -/
theorem reach_of_bound (hk : 1 ≤ k) (hb : (budget s').getD 0 ≤ k)
    (ht : R k s t) (hr : U.Reach s s') : ∃ t', V.Reach t t' ∧ R k s' t' :=
  Proofs.Snapshot.reach_of_bound h hk hb ht hr

/-- Choose a capacity before choosing the related target state. -/
theorem div_bound (hd : U.Div s) :
    ∃ k, 1 ≤ k ∧ (budget s).getD 0 ≤ k ∧ ∀ t, R k s t → V.Div t :=
  Proofs.Snapshot.div_bound h hd

/-- A single capacity suffices for infinitely many marked moves. -/
theorem inf_bound (hi : U.Inf s) :
    ∃ k, 1 ≤ k ∧ (budget s).getD 0 ≤ k ∧ ∀ t, R k s t → V.Inf t :=
  Proofs.Snapshot.inf_bound h hi

variable (ht : ∀ k, 1 ≤ k → R k s t)

include ht

theorem reach (hr : U.Reach s s') : ∃ k, 1 ≤ k ∧ ∃ t', V.Reach t t' ∧ R k s' t' := by
  let k := max 1 ((budget s').getD 0)
  have hk : 1 ≤ k := Nat.le_max_left _ _
  exact ⟨k, hk, h.reach_of_bound hk (Nat.le_max_right _ _) (ht k hk) hr⟩

theorem div (hd : U.Div s) : V.Div t := by
  obtain ⟨k, hk, _, hf⟩ := h.div_bound hd
  exact hf t (ht k hk)

theorem inf (hi : U.Inf s) : V.Inf t := by
  obtain ⟨k, hk, _, hf⟩ := h.inf_bound hi
  exact hf t (ht k hk)

/-- The endpoint of the finite prefix is related at the capacity chosen for its divergence. -/
theorem reach_div (hr : U.Reach s s') (hd : U.Div s') :
    ∃ k, 1 ≤ k ∧ ∃ t', V.Reach t t' ∧ R k s' t' ∧ V.Div t' := by
  obtain ⟨k, hk, hb, hf⟩ := h.div_bound hd
  obtain ⟨t', hr', ht'⟩ := h.reach_of_bound hk hb (ht k hk) hr
  exact ⟨k, hk, t', hr', ht', hf t' ht'⟩

end SSA.LocalDivergence.Relay.Snapshot
