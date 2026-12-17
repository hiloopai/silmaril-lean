module

public import Silmaril.Proofs.SSA.CASCounterPair.Updates

/-! Exhaustiveness and attainability of the two schedules in each actual pool. -/

public section
namespace SSA.CASCounterPair.Proofs

open Nom RAV Silmaril.SSA.MixedSCBounds
variable {A : Type} [DecidableEq A] [Infinite A] (l a : A) (m : Mem A)
    (V : RA.View A) (t : ℕ) (ht : 0 < t) {p : Phase} {B : Finset A}

theorem ra_step {d : Pool A × Views A} {n : Mem A} :
    RPoolStep (Atomic.mach A) (p.pool l a, p.views V l a t) (p.mem m V l t ht) B d n ↔
      B = ∅ ∧ ∃ q, Next p q ∧ d = (q.pool l a, q.views V l a t) ∧ n = q.mem m V l t ht := by
  constructor
  · intro s
    cases s
    all_goals
      rcases focus ‹(p.pool l a).tree _ = _› with
        ⟨i, k, rfl, slot, eq⟩ | ⟨k, rfl, eq, rd⟩ | eq | ⟨_, eq⟩
    all_goals first
      | exact (Tree.ret_ne_node _ _ _ eq.symm).elim
      | first | rw [round] at eq | unfold finish at eq
        have kinds := congrArg ActSig.Act.kind (Tree.node_act_inj eq)
        cases kinds
    case base.inl.refl =>
      obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj eq
      obtain ⟨q, tr⟩ := slot_turn slot
      obtain ⟨empty, rfl, rfl, e⟩ := (ra_turn V l a t ht m tr).1 ‹_›
      exact ⟨empty, q, turn_next tr, congrArg₂ Prod.mk (update_pool l a tr) (update_views l a V t tr), e⟩
    case join.inr.inl.refl =>
      obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj eq
      obtain ⟨f, rfl, rfl⟩ := rd ‹_›
      exact ⟨rfl, _, .join f, congrArg₂ Prod.mk (joined_pool l _ f) (joined_views l _ V t f), rfl⟩
  · rintro ⟨rfl, q, edge, rfl, rfl⟩
    obtain ⟨i, k, tr⟩ | ⟨f, rfl, rfl⟩ := next_cases edge
    · rw [← update_pool l a tr, ← update_views l a V t tr]
      exact .base (spinning (turn_slot tr)) ((ra_turn V l a t ht m tr).2 ⟨rfl, rfl, rfl, rfl⟩)
        (by simp) (by simp)
    · rw [← joined_pool l a f, ← joined_views l a V t f]
      exact .join (parent_both f) (ready f)

theorem sc_step (h : Heap A) {d : Pool A} {n : Heap A} :
    (strong A).PoolStep (p.pool l a) (p.heap h l) B d n ↔
      B = ∅ ∧ ∃ q, Next p q ∧ d = q.pool l a ∧ n = q.heap h l := by
  constructor
  · intro s
    cases s
    all_goals
      rcases focus ‹(p.pool l a).tree _ = _› with
        ⟨i, k, rfl, slot, eq⟩ | ⟨k, rfl, eq, rd⟩ | eq | ⟨_, eq⟩
    all_goals first
      | exact (Tree.ret_ne_node _ _ _ eq.symm).elim
      | first | rw [round] at eq | unfold finish at eq
        have kinds := congrArg ActSig.Act.kind (Tree.node_act_inj eq)
        cases kinds
    case base.inl.refl =>
      obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj eq
      obtain ⟨q, tr⟩ := slot_turn slot
      obtain ⟨empty, rfl, e⟩ := (sc_turn l h tr).1 ‹_›
      exact ⟨empty, q, turn_next tr, update_pool l a tr, e⟩
    case join.inr.inl.refl =>
      obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj eq
      obtain ⟨f, rfl, rfl⟩ := rd ‹_›
      exact ⟨rfl, _, .join f, joined_pool l _ f, rfl⟩
  · rintro ⟨rfl, q, edge, rfl, rfl⟩
    obtain ⟨i, k, tr⟩ | ⟨f, rfl, rfl⟩ := next_cases edge
    · rw [← update_pool l a tr]
      exact .base (spinning (turn_slot tr)) ((sc_turn l h tr).2 ⟨rfl, rfl, rfl⟩) (by simp)
    · rw [← joined_pool l a f]
      exact .join (parent_both f) (ready f)

theorem ra_three {C D : Finset A} {u v w : Mem A} {d e f : Pool A × Views A} :
    (RPoolStep (Atomic.mach A) (Phase.race.pool l a, Phase.race.views V l a t)
        (Phase.race.mem m V l t ht) B d u ∧
      RPoolStep (Atomic.mach A) d u C e v ∧ RPoolStep (Atomic.mach A) e v D f w) ↔
    B = ∅ ∧ C = ∅ ∧ D = ∅ ∧ ∃ i,
      d = ((Phase.won i).pool l a, (Phase.won i).views V l a t) ∧ u = (Phase.won i).mem m V l t ht ∧
      e = ((Phase.retry i).pool l a, (Phase.retry i).views V l a t) ∧ v = u ∧
      f = ((Phase.both i).pool l a, (Phase.both i).views V l a t) ∧ w = (Phase.both i).mem m V l t ht := by
  constructor
  · rintro ⟨s₁, s₂, s₃⟩
    obtain ⟨b, _, win, rfl, rfl⟩ := (ra_step l a m V t ht).1 s₁
    obtain ⟨c, _, miss, rfl, rfl⟩ := (ra_step l a m V t ht).1 s₂
    obtain ⟨d, _, hit, rfl, rfl⟩ := (ra_step l a m V t ht).1 s₃
    cases win; cases miss; cases hit
    exact ⟨b, c, d, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl, i, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨(ra_step l a m V t ht).2 ⟨rfl, _, .win i, rfl, rfl⟩,
      (ra_step l a m V t ht).2 ⟨rfl, _, .miss i, rfl, rfl⟩,
      (ra_step l a m V t ht (p := .retry i)).2 ⟨rfl, _, .hit i, rfl, rfl⟩⟩

theorem sc_three (h : Heap A) {C D : Finset A} {u v w : Heap A} {d e f : Pool A} :
    ((strong A).PoolStep (Phase.race.pool l a) (Phase.race.heap h l) B d u ∧
      (strong A).PoolStep d u C e v ∧ (strong A).PoolStep e v D f w) ↔
    B = ∅ ∧ C = ∅ ∧ D = ∅ ∧ ∃ i,
      d = (Phase.won i).pool l a ∧ u = h.set l (.num 1) ∧
      e = (Phase.retry i).pool l a ∧ v = u ∧
      f = (Phase.both i).pool l a ∧ w = h.set l (.num 2) := by
  constructor
  · rintro ⟨s₁, s₂, s₃⟩
    obtain ⟨b, _, win, rfl, rfl⟩ := (sc_step l a h).1 s₁
    obtain ⟨c, _, miss, rfl, rfl⟩ := (sc_step l a h).1 s₂
    obtain ⟨d, _, hit, rfl, rfl⟩ := (sc_step l a h).1 s₃
    cases win; cases miss; cases hit
    exact ⟨b, c, d, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl, i, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨(sc_step l a h).2 ⟨rfl, _, .win i, rfl, rfl⟩,
      (sc_step l a h (p := .won i)).2 ⟨rfl, _, .miss i, rfl, rfl⟩,
      (sc_step l a h (p := .retry i)).2 ⟨rfl, _, .hit i, rfl, rfl⟩⟩

end SSA.CASCounterPair.Proofs
