module

public import Silmaril.SSA.ExecGhost.Choice.Defs
import Silmaril.Proofs.SSA.ExecGhost.Choice

/-!
# Binary choice in Krishnaswami's machine

New proofs for *ssa-v2*, notes/concurrent/ghost.md, decision 45.
-/

public section

namespace SSA.ExecGhost

open Nom SepAlg Machine
open scoped Pointwise

variable {𝔸 W X : Type} {S : ActSig} [DecidableEq 𝔸] [Infinite 𝔸]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 X] (M : Machine 𝔸 S W)
  {B : Finset 𝔸} {w w' : W} {x : X}

theorem choice_equivariant {M : Machine 𝔸 S W} (hM : M.Equivariant) :
    (choiceMachine M).Equivariant :=
  Proofs.choice_equivariant hM

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem flip_step (b : Bit) :
    (choiceMachine M).ActStep (flip S) w B b w' ↔ B = ∅ ∧ w' = w :=
  Proofs.flip_step M b

theorem flip_exits (b : Bit) :
    (choiceMachine M).Exits (Tree.op (flip S)) w ∅ b w :=
  Proofs.flip_exits M b

/-- The two results remain distinct even modulo renaming of private names. -/
theorem flip_not_oneOut (w : W) : ¬ (choiceMachine M).OneOut (Tree.op (flip S)) w :=
  Proofs.flip_not_oneOut M w

/-- This is the concurrent segment predicate used by the standard effect model. -/
theorem flip_not_psiRo (hM : M.Equivariant) (D : Finset 𝔸) (h : W) :
    ¬ (choiceMachine M).psiRo Bit D (Tree.op (flip S)) h :=
  Proofs.flip_not_psiRo M hM D h

theorem exits_flip_node {κ : (withFlip S).R (flip S) → Tree (withFlip S).R X}
    (h : ∀ b, Avoids (∅ : Finset 𝔸) (κ b)) :
    (choiceMachine M).Exits (Tree.node (R := (withFlip S).R) (flip S) κ) w B x w' ↔
      ∃ b, (choiceMachine M).Exits (κ b) w B x w' :=
  Proofs.exits_flip_node M h

/-- Two independent calls can disagree. Copying the value of one call cannot. -/
theorem duplicate_counterexample (w : W) :
    (choiceMachine M).Exits (twice S) w ∅ (.inl (), .inr ()) w ∧
      ¬ (choiceMachine M).Exits (shared S) w ∅ (.inl (), .inr ()) w :=
  Proofs.duplicate_counterexample M w

theorem shows_flip_node {κ : (withFlip S).R (flip S) → Tree (withFlip S).R X}
    (h : ∀ b, Avoids (∅ : Finset 𝔸) (κ b)) (o : Outcome 𝔸 W X) :
    shows (choiceMachine M) (Tree.node (flip S) κ) w o ↔
      ∃ b, shows (choiceMachine M) (κ b) w o :=
  Proofs.shows_flip_node M h o

variable {l r t : Tree (withFlip S).R X}

omit [Infinite 𝔸] in
theorem supported_choose (hl : Avoids (∅ : Finset 𝔸) l) (hr : Avoids (∅ : Finset 𝔸) r) :
    Avoids (∅ : Finset 𝔸) (choose l r) :=
  Proofs.supported_choose hl hr

theorem shows_choose (hl : Avoids (∅ : Finset 𝔸) l) (hr : Avoids (∅ : Finset 𝔸) r)
    (o : Outcome 𝔸 W X) : shows (choiceMachine M) (choose l r) w o ↔
      shows (choiceMachine M) l w o ∨ shows (choiceMachine M) r w o :=
  Proofs.shows_choose M hl hr o

theorem flip_discard (hl : Avoids (∅ : Finset 𝔸) l) (o : Outcome 𝔸 W X) :
    shows (choiceMachine M) (choose l l) w o ↔ shows (choiceMachine M) l w o :=
  (shows_choose M hl hl o).trans ⟨fun h => h.elim id id, Or.inl⟩

theorem flip_swap (hl : Avoids (∅ : Finset 𝔸) l) (hr : Avoids (∅ : Finset 𝔸) r)
    (o : Outcome 𝔸 W X) :
    shows (choiceMachine M) (choose l r) w o ↔ shows (choiceMachine M) (choose r l) w o := by
  rw [shows_choose M hl hr, shows_choose M hr hl, or_comm]

theorem flip_assoc (hl : Avoids (∅ : Finset 𝔸) l) (hr : Avoids (∅ : Finset 𝔸) r)
    (ht : Avoids (∅ : Finset 𝔸) t) (o : Outcome 𝔸 W X) :
    shows (choiceMachine M) (choose (choose l r) t) w o ↔
      shows (choiceMachine M) (choose l (choose r t)) w o := by
  rw [shows_choose M (supported_choose hl hr) ht, shows_choose M hl (supported_choose hr ht),
    shows_choose M hl hr, shows_choose M hr ht, or_assoc]

theorem flip_not_det {P : Set W} (hp : P.Nonempty) :
    ¬ (choiceMachine M).Det (Tree.op (flip S)) P :=
  fun h => hp.elim fun v hv => flip_not_oneOut M v (h v hv _ _ (join_emp v))

theorem flip_not_ro {P : Set W} (hp : P.Nonempty) :
    ¬ (choiceMachine M).Ro (Tree.op (flip S)) P :=
  fun h => flip_not_det M hp h.det

end SSA.ExecGhost
