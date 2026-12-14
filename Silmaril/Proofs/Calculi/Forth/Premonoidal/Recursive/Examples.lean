module

public import Silmaril.Calculi.Forth.Premonoidal.Recursive.Examples.Defs
import Silmaril.Proofs.Calculi.Forth.Premonoidal.Recursive.Adequacy

public section
namespace Silmaril.Calculi.Forth.Premonoidal.Recursive.Examples.Proofs
open Typed Concrete
open Denotation.Examples (rules)
open scoped Elgot.Nondet
variable (m : Type → Type) [Monad m] [LawfulMonad m]

theorem realizes : Realizes (raw m) (countdown m) := by
  rintro p i o ⟨e, he, s, rfl, rfl⟩ x w
  change e = ⟨[], [()]⟩ at he
  subst e
  change Stack spec s at x
  change pure _ = reply <$> ((fun z => Data.append z x) <$>
    (countdown m p ⟨[], [()]⟩ rfl Data.empty)).run w
  rw [StateT.run_map]
  change _ = reply <$> (fun y => (Data.append y.1 x, y.2)) <$>
    (pure (Data.empty.push (w != 0), w - 1) : m _)
  simp only [map_pure]
  rfl

variable [Elgot.Iterate m] [Elgot.LawfulElgotMonad m]

private theorem poll_step (w : Nat) :
    Denotation.calls rules (raw m) true ⟨[], w⟩ =
      Denotation.calls rules (raw m) (w != 0) ⟨[], w - 1⟩ := by
  rw [Denotation.calls_unfold]
  change Denotation.code rules (raw m) [.prim (), .branch true false] ⟨[], w⟩ = _
  rw [Denotation.code_prim]
  simp only [raw, pure_bind, Denotation.after]
  rw [Denotation.code_branch]
  have hk : Denotation.after (Denotation.code rules (raw m) []) = pure := by
    funext r
    cases r <;> simp [Denotation.after]
  simp only [hk, bind_pure]
  cases w <;> rfl

private theorem calls_result (w : Nat) :
    Denotation.calls rules (raw m) true ⟨[], w⟩ = pure (.ok ⟨[], 0⟩) := by
  induction w with
  | zero =>
    rw [poll_step, Denotation.calls_unfold]
    exact Denotation.code_nil _ _ _
  | succ w ih =>
    rw [poll_step]
    exact ih

theorem result (w : Nat) :
    (run rules definitions (countdown m) poll Data.empty).run w =
      pure (Data.empty.push true, 0) := by
  apply Recursive.Proofs.reply_inj
  rw [← code_eq rules definitions (realizes m), Denotation.code_cons]
  change Denotation.calls rules (raw m) true ⟨[], w⟩ >>= _ = _
  rw [calls_result, pure_bind]
  simp [Denotation.after, Denotation.code_lit, reply, Data.empty, Stack.push]

theorem graph_realizes : Realizes (Denotation.relational (Effects.graph (raw Id))) (countdown SetM) := by
  have hg : Denotation.relational (Effects.graph (raw Id)) = raw SetM := by
    funext p st
    apply Elgot.Nondet.ext
    intro r
    change raw Id p st = r ↔ r ∈ₘ (pure (raw Id p st) : SetM _)
    rw [Elgot.Nondet.mem_pure_iff, eq_comm]
  rw [hg]
  exact realizes SetM

theorem countdown_exec (w : Nat) (r : Effects.Reply Bool Nat) :
    Effects.Exec rules (Effects.graph (raw Id)) (Denotation.Examples.poll w) r ↔
      r = .ok ⟨[true], 0⟩ := by
  have he := exec_iff rules definitions graph_realizes poll Data.empty w r
  rw [result] at he
  simpa [Elgot.Nondet.mem_pure_iff, reply, Data.empty, Stack.push, Denotation.Examples.poll] using he

theorem spin_empty (y : Stack spec [] × Nat) :
    ¬ y ∈ₘ (run Denotation.Examples.spin spinBodies (countdown SetM) (spinCall true)
      Data.empty).run 0 := by
  intro hy
  have ht := (tree_iff Denotation.Examples.spin spinBodies graph_realizes (spinCall true)
    Data.empty 0 (reply y)).mpr ⟨y, hy, rfl⟩
  simp only [Data.empty, Denotation.Examples.spin_eq] at ht
  exact Denotation.not_returns_bottom ht

theorem fault_not_realizable (h : Prefix spec (StateT Nat SetM)) :
    ¬ Realizes (Denotation.relational Denotation.Examples.channel) h := by
  intro hh
  obtain ⟨_, _, eq⟩ := (tree_iff rules definitions hh poll Data.empty 0 _).mp
    Denotation.Examples.failure
  cases eq

end Silmaril.Calculi.Forth.Premonoidal.Recursive.Examples.Proofs
