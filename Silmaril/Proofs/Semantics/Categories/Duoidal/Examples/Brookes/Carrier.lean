module

public import Silmaril.Semantics.Categories.Duoidal.Examples.Brookes.Carrier.Defs
import Silmaril.Semantics.Brookes.Iteration.Thms

public section

namespace Silmaril.Proofs.Semantics.Categories.Duoidal.Examples.Brookes

open Silmaril.Semantics.Brookes
open Silmaril.Semantics.Categories.Duoidal.Examples.Brookes

universe u v w

variable {Store : Type u} {A : Type v} {B : Type w}

private theorem forget_command (p : Command Store) : p.forget = p := by
  apply Behavior.ext
  intro trace result
  cases result
  constructor
  · rintro ⟨⟨⟩, h⟩
    exact h
  · exact fun h => ⟨(), h⟩

private theorem forget_mapResult (f : A → B) (p : Behavior Store A) :
    (p.mapResult f).forget = p.forget := by
  apply Behavior.ext
  intro trace result
  constructor
  · rintro ⟨_, a, h, _⟩
    exact ⟨a, h⟩
  · rintro ⟨a, h⟩
    exact ⟨f a, a, h, rfl⟩

theorem seq_mono {a a' b b' : Command Store} (ha : a ≤ a') (hb : b ≤ b') :
    Command.seq a b ≤ Command.seq a' b' :=
  Behavior.bind_mono ha (fun _ => hb)

theorem parallel_mono {a a' b b' : Command Store} (ha : a ≤ a') (hb : b ≤ b') :
    Command.parallel a b ≤ Command.parallel a' b' := by
  intro trace result h
  cases result
  obtain ⟨left, right, merged, hl, hr, shuffle, reduces⟩ := Command.parallel_accepts_iff.mp h
  exact Command.parallel_accepts_iff.mpr ⟨left, right, merged, ha hl, hb hr, shuffle, reduces⟩

theorem parallel_assoc (a b c : Command Store) :
    Command.parallel (Command.parallel a b) c = Command.parallel a (Command.parallel b c) := by
  have assoc := congrArg Behavior.forget (Behavior.parallel_assoc a b c)
  simpa only [forget_mapResult, Behavior.forget_parallel, forget_command] using assoc

theorem exchange (a b c d : Command Store) :
    Command.seq (Command.parallel a b) (Command.parallel c d) ≤
      Command.parallel (Command.seq a c) (Command.seq b d) := by
  let first := (Behavior.parallel a b).bind (fun _ => Behavior.parallel c d)
  let second := Behavior.parallel (a.bind (fun _ => c)) (b.bind (fun _ => d))
  have first_forget : first.forget = Command.seq (Command.parallel a b) (Command.parallel c d) := by
    simp only [first, Behavior.forget_bind_const, Behavior.forget_parallel, forget_command]
  have second_forget : second.forget = Command.parallel (Command.seq a c) (Command.seq b d) := by
    simp only [second, Behavior.forget_parallel, Behavior.forget_bind_const, forget_command]
  rw [← first_forget, ← second_forget]
  intro trace result h
  obtain ⟨⟨left, right⟩, hrun⟩ := h
  exact ⟨(left, right), Behavior.interchange_inclusion
    (p := a) (q := b) (k := fun _ => c) (l := fun _ => d) hrun⟩

theorem staged_word : staged.accepts [(1, 2), (0, 1)] () := by
  unfold staged
  rw [Command.parallel_skip, Command.skip_parallel]
  exact Behavior.bind_accepts_iff.mpr
    ⟨[(1, 2)], [(0, 1)], (), Behavior.atomic_completes_iff.mpr ⟨rfl, rfl⟩,
      Behavior.atomic_completes_iff.mpr ⟨rfl, rfl⟩, .refl _⟩

private theorem independent_accepts_reverse : independent.accepts [(0, 1), (1, 2)] () := by
  unfold independent
  rw [Command.seq_skip, Command.skip_seq]
  exact Command.parallel_accepts_iff.mpr
    ⟨[(1, 2)], [(0, 1)], [(0, 1), (1, 2)],
      Behavior.atomic_completes_iff.mpr ⟨rfl, rfl⟩,
      Behavior.atomic_completes_iff.mpr ⟨rfl, rfl⟩,
      .right (0, 1) (.left (1, 2) .nil), .refl _⟩

private theorem reduce_reverse_word : Reduces (Store := Nat) [(0, 1), (1, 2)] [(0, 2)] :=
  (Reduces.refl _).tail (Rewrite.mumble [] [] 0 1 2)

theorem reverse_schedule : independent.completes 0 2 () ∧ ¬ staged.completes 0 2 () := by
  refine ⟨independent.stable independent_accepts_reverse reduce_reverse_word, ?_⟩
  unfold staged
  rw [Command.parallel_skip, Command.skip_parallel]
  intro h
  obtain ⟨_, hleft, _⟩ := Command.seq_completes_iff.mp h
  exact Nat.noConfusion (Behavior.atomic_completes_iff.mp hleft).1

theorem reverse_word :
    independent.accepts [(0, 1), (1, 2)] () ∧ ¬ staged.accepts [(0, 1), (1, 2)] () :=
  ⟨independent_accepts_reverse, fun h => reverse_schedule.2 (staged.stable h reduce_reverse_word)⟩

end Silmaril.Proofs.Semantics.Categories.Duoidal.Examples.Brookes
