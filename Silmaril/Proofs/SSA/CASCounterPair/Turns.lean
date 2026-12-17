module

public import Silmaril.Proofs.SSA.CASCounterPair.Actors
public import Silmaril.Proofs.SSA.CASCounterPair.Compare
import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Part1.Thms

public section
namespace SSA.CASCounterPair.Proofs

open Nom RAV Silmaril.SSA.MixedSCBounds
variable {p q : Phase} {i : Side} {k : ℕ}

theorem turn_slot (h : Turn p i k q) : p.slot i = .trying k := by
  cases h with
  | win => rfl
  | miss j | hit j => cases j <;> rfl

theorem slot_turn (h : p.slot i = .trying k) : ∃ q, Turn p i k q := by
  cases p with
  | race => cases h; exact ⟨_, .win i⟩
  | won j => cases i <;> cases j <;> cases h <;> exact ⟨_, .miss _⟩
  | retry j => cases i <;> cases j <;> cases h <;> exact ⟨_, .hit _⟩
  | both j | joined j => cases i <;> cases j <;> cases h

theorem turn_next (h : Turn p i k q) : Next p q := by cases h <;> constructor

theorem next_cases (h : Next p q) :
    (∃ i k, Turn p i k q) ∨ ∃ f, p = .both f ∧ q = .joined f := by
  cases h with
  | win f => exact .inl ⟨_, _, .win f⟩
  | miss f => exact .inl ⟨_, _, .miss f⟩
  | hit f => exact .inl ⟨_, _, .hit f⟩
  | join f => exact .inr ⟨f, rfl, rfl⟩

variable {A : Type} [DecidableEq A] (V : RA.View A) (l a : A) (t : ℕ) (ht : 0 < t)

theorem turn_view (h : Turn p i k q) :
    (p.views V l a t).view (i.id a) = V.set l (t + k) := by
  cases h <;> cases ‹Side› <;>
    simp only [Phase.views, Side.id, Side.other, Views.view_setView_self] <;> rfl

variable [Infinite A] {B : Finset A} {b : Val A ⊕ PUnit.{1}} {U : RA.View A} {n : Mem A}

theorem ra_turn (m : Mem A) (tr : Turn p i k q) :
    (Atomic.mach A).ActStep ⟨.inr .cas, ((l, .num k, .num (k + 1)), (p.views V l a t).view (i.id a))⟩
      (p.mem m V l t ht) B (b, U) n ↔
    B = ∅ ∧ b = p.reply k ∧ U = V.set l (t + k + 1) ∧ n = q.mem m V l t ht := by
  rw [turn_view V l a t tr]
  have cmp : CASOutcomes.Step l (.num k) (.num (k + 1)) (V.set l (t + k)) (p.mem m V l t ht) b U n ↔
      b = p.reply k ∧ U = V.set l (t + k + 1) ∧ n = q.mem m V l t ht := by
    cases tr with
    | win => exact hit V l t ht m 0
    | miss => exact loser V l t ht m
    | hit => exact hit V l t ht m 1
  constructor
  · intro s
    obtain ⟨hb, hs⟩ := CASDiscard.binder_empty s
    exact ⟨hb, cmp.1 hs⟩
  · rintro ⟨rfl, hs⟩
    exact cmp.2 hs

theorem sc_turn (h : Heap A) {g : Heap A} (tr : Turn p i k q) :
    (strong A).ActStep ⟨.inr .cas, (l, .num k, .num (k + 1))⟩ (p.heap h l) B b g ↔
      B = ∅ ∧ b = p.reply k ∧ g = q.heap h l := by
  rw [cas_iff]
  cases tr <;> simp [compareSwap, Phase.heap, Phase.reply, Phase.writes, Heap.set_val, Std.set_set, eq_comm]

end SSA.CASCounterPair.Proofs
