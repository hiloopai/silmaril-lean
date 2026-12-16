module

public import Silmaril.SSA.RAMovingFrame.Defs
import Silmaril.Proofs.SSA.RAMovingFrame.Replay
import Silmaril.Proofs.SSA.RAMovingFrame.Order
import Silmaril.Proofs.SSA.RAMovingFrame.Gap

public section

namespace Silmaril.Proofs.SSA.RAMovingFrame

open _root_.SSA Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame
open scoped Pointwise

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]
  {τ x : A} {v b : V} {c d : Tree (raSig A V).R X} {h k l : WStore A V} {B : Finset A}

/-- Store simulation gives representative-level program refinement. -/
theorem tracks_replay {C : Clock A} (e : Tracks C h.val k.val) : Replay c h c k := by
  exact ⟨tracks_faults e, fun r => ⟨C, tracks_exits e r⟩, tracks_diverges e⟩

/-- Even when each run needs a different embedding, replays compose. -/
theorem replay_trans {f : Tree (raSig A V).R X} (r : Replay c h d k) (s : Replay d k f l) :
    Replay c h f l := by
  refine ⟨s.faults ∘ r.faults, ?_, s.diverges ∘ r.diverges⟩
  intro B z m run
  obtain ⟨C, _, e, p⟩ := r.exits run
  obtain ⟨D, _, e', q⟩ := s.exits e
  exact ⟨compose C D, _, e', tracks_trans p q⟩

theorem write_inv (st : (raW A V).Step (storeThen τ x v c) h B d k) :
    B = ∅ ∧ d = c ∧ Out τ x (writeF x v) h.val () k.val := by
  obtain ⟨O, z, s, m, sub, _, _, eq⟩ := (Step.of_sub st).node_inv
  obtain ⟨rfl, w⟩ := relStep_mem s m sub
  exact ⟨rfl, eq, w⟩

theorem write_step (hc : Tree.FinSupp A c) (out : Out τ x (writeF x v) h.val () k.val) :
    (raW A V).Step (storeThen τ x v c) h ∅ c k := by
  let a : (raSig A V).Act := ⟨.write, (τ, x, v)⟩
  have st : (raMachine A V).Step (storeThen τ x v c) h.val ∅ c k.val :=
    Step.node_fin (Tree.finSupp_node_const a hc) (b := ()) (relStep_some ⟨(), _, out⟩)
      ⟨(), _, out, rfl⟩
  obtain ⟨_, eq, st'⟩ := st.sub ra_keeps
  rwa [Subtype.ext eq] at st'

/-- The writer may insert a deleted write just before its retained message.
Frames referring only to the original history are visible to this clock. -/
theorem expand_step (hc : Tree.FinSupp A c) (cur : Appends h.val τ x)
    (names : supp (𝔸 := A) b ⊆ insert x (supp v))
    (st : (raW A V).Step (storeThen τ x v c) h B d k) :
    B = ∅ ∧ d = c ∧ ∃ n k₁ k₂,
      (raW A V).Step (storeThen τ x b (storeThen τ x v c)) h ∅ (storeThen τ x v c) k₁ ∧
      (raW A V).Step (storeThen τ x v c) k₁ ∅ c k₂ ∧ Tracks (gap x n) k.val k₂.val ∧
      ∀ g, SeesOld x h.val g → Visible (gap x n) g := by
  obtain ⟨rfl, rfl, out⟩ := write_inv st
  obtain ⟨n, w₁, w₂, s, t, e, bound⟩ := expand_write h.property cur names out
  let k₁ : WStore A V := ⟨w₁, h.wf.write s⟩
  let k₂ : WStore A V := ⟨w₂, k₁.wf.write t⟩
  refine ⟨rfl, rfl, n, k₁, k₂, write_step (Tree.finSupp_node_const _ hc) s, write_step hc t,
    e, ?_⟩
  obtain ⟨_, H, _, hx, _⟩ := cur
  intro g old
  constructor
  · intro a d U key view y
    by_cases eq : y = x
    · subst y
      have le := bound H hx _ (old.2 a d U H key view hx)
      simp [gap, Nat.not_lt.mpr le]
    · simp [gap, eq]
  · intro y K key eq
    change y = x at eq
    subst y
    rw [old.1] at key
    cases key

/-- Eliminate an overwritten write before any supported continuation, including a loop. -/
theorem eliminate_write (hc : Tree.FinSupp A c) (cur : Appends h.val τ x)
    (names : supp (𝔸 := A) b ⊆ insert x (supp v)) :
    Replay (storeThen τ x v c) h (storeThen τ x b (storeThen τ x v c)) h := by
  constructor
  · intro f
    rcases faults_node f with fault | ⟨_, _, _, st, ft⟩
    · obtain ⟨U, H, a, k, _⟩ := cur
      exact (sub_step_ne_none.mpr (write_ne_none_iff.mpr ⟨U, H, a, k⟩) fault).elim
    obtain ⟨rfl, rfl, _, _, _, s, t, e, _⟩ := expand_step hc cur names st
    exact Halts.step s (Halts.step t (tracks_faults e ft))
  · intro B z l run
    obtain ⟨_, _, _, _, st, r, rfl⟩ := exits_node run
    obtain ⟨rfl, rfl, _, _, _, s, t, e, _⟩ := expand_step hc cur names st
    obtain ⟨m, r', p⟩ := tracks_exits e r
    exact ⟨_, m, by simpa using Exits.step s (Exits.step t r'), p⟩
  · intro dv
    obtain ⟨_, _, _, st, tail⟩ := diverges_node dv
    obtain ⟨rfl, rfl, _, _, _, s, t, e, _⟩ := expand_step hc cur names st
    exact Diverges.step s (Diverges.step t (tracks_diverges e tail))

end Silmaril.Proofs.SSA.RAMovingFrame
