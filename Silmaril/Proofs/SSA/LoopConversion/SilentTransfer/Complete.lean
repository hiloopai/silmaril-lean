module

public import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Steps

/-! Induction on a terminating private computation, without a fuel bound.
The step and divergence judgments are Neel Krishnaswami's. -/

@[expose] public section
namespace SSA.LoopConversion.SilentTransfer.Proofs

open Nom SepAlg Machine Designated.SC.Std
open scoped ProdAlg
noncomputable section

variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
  {c : (model A).T X} {w v : Heap A} {a : (model A).sig.Act} {κ : (model A).sig.R a → (model A).T X}

abbrev Ex (c : (model A).T X) (w : Heap A) (x : X) (v : Heap A) := (model A).Mt.Exits c w ∅ x v

structure Complete (c : (model A).T X) (w : Heap A) : Prop where
  confined : Confined (model A).Mt c w
  ends : ¬ (model A).Mt.Diverges c w

namespace Complete

theorem ret (x : X) (w : Heap A) : Complete (Tree.ret x) w :=
  ⟨⟨Acts.ret _ _, not_faults_ret _⟩, not_diverges_ret _⟩

theorem ok (h : Complete (Tree.node a κ) w) : (model A).Mt.step a w ≠ none :=
  fun e => h.confined.2 (halts_node_iff.mpr (.inl e))

theorem child (h : Complete (Tree.node a κ) w) {b : (model A).sig.R a}
    (s : (model A).Mt.ActStep a w ∅ b v) (av : Avoids (∅ : Finset A) (Tree.node a κ)) :
    Complete (κ b) v :=
  ⟨⟨h.confined.1.node.2 _, fun e => h.confined.2 (halts_node_iff.mpr (.inr ⟨_, _, _, s, av, e⟩))⟩,
    fun e => h.ends (diverges_node_iff.mpr ⟨_, _, _, s, av, e⟩)⟩

theorem node (acts : Acts (StableAct (model A).Mt) (Tree.node a κ))
    (ok : (model A).Mt.step a w ≠ none)
    (next : ∀ b v, (model A).Mt.ActStep a w ∅ b v → Complete (κ b) v) : Complete (Tree.node a κ) w := by
  have empty {B b v} (s : (model A).Mt.ActStep a w B b v) : B = ∅ := by
    obtain ⟨_, eq, hit, sub, _⟩ := s
    exact (acts.node.1.preserves eq hit sub).1
  refine ⟨⟨acts, fun bad => ?_⟩, fun div => ?_⟩
  · rcases halts_node_iff.mp bad with bad | ⟨_, _, _, s, _, bad⟩
    · exact ok bad
    rw [empty s] at s
    exact (next _ _ s).confined.2 bad
  · obtain ⟨_, _, _, s, _, div⟩ := diverges_node_iff.mp div
    rw [empty s] at s
    exact (next _ _ s).ends div

theorem induct (P : (model A).T X → Heap A → Prop) (h : Complete c w) (av : Avoids (∅ : Finset A) c)
    (leaf : ∀ x u, P (Tree.ret x) u)
    (act : ∀ a κ u, Complete (Tree.node a κ) u → Avoids (∅ : Finset A) (Tree.node a κ) →
      (∀ b z, (model A).Mt.ActStep a u ∅ b z → P (κ b) z) → P (Tree.node a κ) u) : P c w := by
  by_contra fail
  apply h.ends
  refine ⟨fun t u => Complete t u ∧ Avoids (∅ : Finset A) t ∧ ¬ P t u, ⟨h, av, fail⟩, ?_⟩
  rintro t u ⟨all, ⟨D, hs, hd⟩, no⟩
  rcases Tree.cases t with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · exact .inl rfl
  · exact (no (leaf _ _)).elim
  have bad := mt (act _ _ _ all ⟨D, hs, hd⟩) no
  push Not at bad
  obtain ⟨b, z, st, no⟩ := bad
  exact .inr ⟨∅, _, _, step_node_iff.mpr ⟨b, st, ⟨D, hs, hd⟩, rfl⟩,
    all.child st ⟨D, hs, hd⟩, ⟨_, Tree.supports_node_sub hs b, by simp⟩, no⟩

end Complete

theorem exNode (av : Avoids (∅ : Finset A) (Tree.node a κ)) {x : X} :
    Ex (Tree.node a κ) w x v ↔ ∃ b z, (model A).Mt.ActStep a w ∅ b z ∧ Ex (κ b) z x v := by
  constructor
  · intro ex
    obtain ⟨_, b, z, _, st, _, tail, eq⟩ := exits_node_iff.mp ex
    obtain ⟨rfl, rfl⟩ := Finset.union_eq_empty.mp eq.symm
    exact ⟨b, z, st, tail⟩
  rintro ⟨b, z, st, tail⟩
  exact exits_node_iff.mpr ⟨_, b, z, _, st, av, tail, by simp⟩

end
end SSA.LoopConversion.SilentTransfer.Proofs
