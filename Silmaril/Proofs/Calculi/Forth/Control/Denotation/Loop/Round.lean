module

public import Silmaril.Proofs.Calculi.Forth.Control.Denotation.Loop.Machine
public import Silmaril.Calculi.Forth.Denotation.Composition.Thms
public import Silmaril.Semantics.Elgot.Partition.Thms

/-! # Contract one complete traversal of the router to one feedback edge -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Control.Denotation.Proofs.Loop

open Elgot
open Forth.Denotation (denote code)

universe v
variable {α Φ W : Type} {m : Type → Type v}
variable [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
variable (n : Nat) (router : Program α Φ) (h : Effects.HandlerM m (Cell α) (Prim Φ) W)

/-- The outer iterator resumes only at the marked loop head. -/
private def inner : Phase α Φ W → Bool
  | .head .. => false
  | _ => true

private def group := iter (partitionStepByTarget (step n router h) inner)

private theorem unfold_group (x : Phase α Φ W) :
    group n router h x = (step n router h x >>= fun r =>
      Sum.elim pure (group n router h) (partitionTransfer inner r)) := by
  rw [group, congrFun (LawfulElgotMonad.fixpoint _) x]
  simp only [partitionStepByTarget, map_eq_pure_bind, bind_assoc, pure_bind]

/-- The inner iterator executes an entire router in isolation. Its own
calls can recurse arbitrarily without crossing the marked back edge. -/
private theorem run_group (c : Config α Φ W) (d : Nat) :
    group n router h (.run c d) =
      (denote rules h c >>= pure ∘ next (fun t => .head t (d + 1))) := by
  let start := fun c : Config α Φ W => Phase.run c d
  let exit : Reply α W → (Reply α W ⊕ Phase α Φ W) ⊕ Phase α Φ W :=
    Sum.inl ∘ next (fun t => .head t (d + 1))
  apply iter_transfer (Effects.stepM rules h)
    (partitionStepByTarget (step n router h) inner) start exit
  intro u
  simp only [partitionStepByTarget, start, step, map_eq_pure_bind, bind_assoc, pure_bind,
    Function.comp_apply]
  apply bind_congr
  intro r
  cases r with
  | inl v => cases v <;> rfl
  | inr _ => rfl

private theorem drain_group (s : Store α W) (d : Nat) :
    group n router h (.drain s d) = pure (.inl (.ok s)) := by
  induction d with
  | zero => rw [unfold_group]; simp [step, partitionTransfer]
  | succ d ih => rw [unfold_group]; simp [step, partitionTransfer, inner, ih]

/-- The same feedback without administrative phases or pending empty frames. -/
def round (s : Store α W) : m (Reply α W ⊕ Store α W) :=
  h (.stack (.localExit n)) s >>= fun
    | .error e t => pure (.inl (.error e t))
    | .ok ⟨[], w⟩ => pure (.inl (.error .underflow ⟨[], w⟩))
    | .ok ⟨a :: xs, w⟩ => if (rules (Φ := Φ)).test a then
        code rules h router ⟨xs, w⟩ >>= pure ∘ next id
      else pure (.inl (.ok ⟨xs, w⟩))

private theorem head_group (s : Store α W) (d : Nat) :
    group n router h (.head s d) =
      (round n router h s >>= pure ∘ Sum.map id (fun t => .head t (d + 3))) := by
  rw [unfold_group]
  simp only [step, round, bind_assoc, Function.comp_apply, pure_bind]
  apply bind_congr
  intro r
  cases r with
  | error => simp [next, partitionTransfer]
  | ok t =>
    simp only [next, partitionTransfer, inner, ↓reduceIte, Sum.elim_inr]
    rw [unfold_group]
    rcases t with ⟨_ | ⟨a, xs⟩, w⟩
    · simp [step, partitionTransfer]
    · simp only [step, pure_bind, partitionTransfer, inner, ↓reduceIte, Sum.elim_inr]
      rw [unfold_group]
      cases (rules (Φ := Φ)).test a with
      | false => simp [step, partitionTransfer, inner, drain_group]
      | true =>
        simp only [step, pure_bind, partitionTransfer, inner, ↓reduceIte, Sum.elim_inr,
          run_group, bind_assoc, Function.comp_apply, Forth.Denotation.code]
        apply bind_congr
        intro r
        cases r <;> rfl

/-- Each local round leaves three extra empty frames. Keep the depth
in a common state space, then forget it by pure uniformity. -/
private theorem iter_head (s : Store α W) (d : Nat) :
    iter (step n router h) (.head s d) = iter (round n router h) s := by
  let joint (z : Store α W × Nat) :=
    round n router h z.1 >>= pure ∘ Sum.map id (fun t => (t, z.2 + 3))
  let mark (z : Store α W × Nat) : Phase α Φ W := .head z.1 z.2
  rw [← iter_partition_target _ inner]
  change iter (group n router h) (mark (s, d)) = _
  refine (iter_uniform joint (group n router h) mark ?_ (s, d)).trans
    (iter_uniform joint (round n router h) Prod.fst ?_ (s, d)).symm
  · intro z
    simp only [mark, head_group, joint, bind_assoc, Function.comp_apply, pure_bind]
    apply bind_congr
    intro r
    cases r <;> rfl
  · intro z
    simp only [joint, bind_assoc, Function.comp_apply, pure_bind]
    refine (bind_pure _).symm.trans (bind_congr ?_)
    intro r
    cases r <;> rfl

theorem iter_round (s : Store α W) :
    code rules h [.call (.loop n router)] s = iter (round n router h) s := by
  rw [Forth.Denotation.code, Forth.Denotation.denote_unfold]
  refine (pure_bind _ _).trans ?_
  change iter (Effects.stepM rules h) (decode n router (.head s 1)) = _
  rw [iter_uniform _ _ _ (square n router h), iter_head]

end Silmaril.Calculi.Forth.Control.Denotation.Proofs.Loop
