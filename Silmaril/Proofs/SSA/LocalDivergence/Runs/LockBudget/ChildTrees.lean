module

public import Silmaril.SSA.LocalDivergence.Runs.LockBudget.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Facts

/-!
# The detached sender and its projection

Independent test of compactness for **Neel Krishnaswami**,
*ssa-v2*, `notes/concurrent/refinement.md` §4.15 (O) at
`014e1d3abdbd796da37553646f2c993516745ff8`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.LockBudget

open Nom SepAlg Pool PoolTraces
open SplitJoin (Owned)
open scoped Pointwise ProdAlg

noncomputable section

attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

namespace Proofs

open Child

variable {X Y : Type}

theorem pre_sem {p : Owned} : p ∈ (thr ℕ).sem pre ↔ p = share false :=
  _root_.SSA.Std.Body.mem_sem_lock

private theorem bind_sender (s : Stage) :
    Tree.bind (run s) (fun _ => ⊥) = run s := by
  let k : Unit → (thr ℕ).Tr Unit := fun _ => ⊥
  apply Tree.eq_dagger_of_fix (H := fun x => Tree.bind (run x) k) _ _ s
  · intro x
    conv_lhs => rw [run, Tree.dagger_fix, Tree.bind_assoc]
    rcases x with n | n | (_ | n) | _ | _
    all_goals rw [body]; first | erw [bind_flip, bind_flip] | erw [bind_send, bind_send]
    all_goals simp only [Tree.ret_bind, Sum.elim_inr]
  · intro x bot
    rw [run, bot, Tree.bot_bind]

theorem bind_launch (k : ℕ → (thr ℕ).Tr X) (a : (thr ℕ).Tr X) (l : X → (thr ℕ).Tr Y) :
    Tree.bind (launch k a) l = launch (fun i => Tree.bind (k i) l) (Tree.bind a l) := by
  erw [launch, Tree.bind_node, launch]
  refine congrArg _ (funext ?_)
  rintro (i | _)
  · erw [Sum.elim_inl, detach, Tree.bind_node]; rfl
  · rfl

theorem project (x : Input ℕ) : Tree.bind (source x) (Tree.rmap erase) = target (erase x) := by
  cases x with
  | inl s =>
    erw [source, parent, bind_launch, erase, target, parent, Tree.bind_assoc]
    simp only [Tree.ret_bind, Tree.bot_bind]
    rfl
  | inr i => rw [source, parent, bind_flip, Tree.ret_bind]; rfl

theorem idle_parent (f : ℕ → X) (x : X) : Tree.dagger (parent f) (.inr x) = run (.spend 0) := by
  have one : Tree.dagger (parent f) (.inr x) =
      flip (Tree.dagger (parent f) (.inr x)) (Tree.dagger (parent f) (.inr x)) := by
    conv_lhs => rw [Tree.dagger_fix, parent, bind_flip, Tree.ret_bind]
    rfl
  let c := fun _ : Unit => flip (Tree.ret (.inr ()) : (thr ℕ).Tr (Unit ⊕ Unit)) (Tree.ret (.inr ()))
  have unique : ∀ u : (thr ℕ).Tr Unit, u = flip u u → u = Tree.dagger c () := by
    intro u eq
    apply Tree.eq_dagger_of_fix (H := fun _ => u) _ _ ()
    · intro _
      dsimp only [c]
      erw [bind_flip, Tree.ret_bind]
      exact eq
    · intro a bot
      rw [Tree.dagger_fix] at bot
      erw [bind_flip] at bot
      exact (Tree.bot_ne_node _ _ bot.symm).elim
  exact (unique _ one).trans (unique _ idle_eq).symm

theorem spawn (f : ℕ → X) (s : Stage) :
    Tree.dagger (parent f) (.inl s) = launch (fun _ => run (.spend 0)) (run s) := by
  erw [Tree.dagger_fix, parent, bind_launch, Tree.bind_assoc]
  simp only [Tree.ret_bind, Sum.elim_inr, Tree.bot_bind]
  exact congrArg₂ launch (funext (fun i => idle_parent f (f i))) (bind_sender s)

theorem same_tree (x : Input ℕ) : Tree.dagger source x = Tree.dagger target (erase x) := by
  rcases x with s | i
  · exact (spawn id s).trans (spawn (fun _ => ()) s).symm
  · exact (idle_parent id i).trans (idle_parent (fun _ => ()) ()).symm

end Proofs
end
end SSA.Designated.SC.Std.LockBudget
