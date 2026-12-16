module

public import Silmaril.SSA.LocalDivergence.Relay.Program.Defs
public import Silmaril.SSA.PoolTraces.Comparison.Finite.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Relay.Program

/-!
# Relay programs and their one-step equations

Every worker phase starts with an action. Workers never return, so sequencing
a round changes only the parent's continuation. This identifies the trees for
the projected round and for both iterated programs in Neel Krishnaswami's pool
calculus. See NOTICES/KrishnaswamiSSA for attribution and source revision.

The equations for individual actions can be used with `rw` or `simp only` to
expose a single transition without expanding the following instruction.
-/

public section
namespace SSA.LocalDivergence.Relay

variable {X Y : Type}

/-- Waiting is an action with no possible response. -/
@[simp] theorem blocked_ne_bot : (blocked : Code X) ≠ ⊥ :=
  (Tree.bot_ne_node _ _).symm

section Worker

variable (w : Worker)

theorem work_eq (p : Phase) : (work w p : Code X) = workerStep w (work w) p :=
  Proofs.work_eq w p

/-- Sequencing the worker preserves its tree at the new result type. -/
@[simp] theorem bind_work (p : Phase) (k : X → Code Y) :
    Tree.bind (work w p) k = work w p :=
  Proofs.bind_work w p k

@[simp] theorem work_ne_bot (p : Phase) : (work w p : Code X) ≠ ⊥ := by
  rw [work_eq]
  cases p <;> exact (Tree.bot_ne_node _ _).symm

theorem work_take (t : Task) :
    (work w (.take t) : Code X) = acquire wire (work w (.look t)) :=
  work_eq w (.take t)

theorem work_look (t : Task) :
    (work w (.look t) : Code X) = readMsg (fun m => work w (respond w t m)) :=
  work_eq w (.look t)

theorem work_make (a : ℤ) (n : ℕ) (t : Task) :
    (work w (.make a n t) : Code X) =
      newLock (.sign w.id a n) (fun l => work w (.collect a n t l)) :=
  work_eq w (.make a n t)

theorem work_collect (a : ℤ) (n : ℕ) (t : Task) (l : ℤ) :
    (work w (.collect a n t l) : Code X) =
      acquire l (work w (.write (.proof l w.id a n) t)) :=
  work_eq w (.collect a n t l)

theorem work_write (m : Msg) (t : Task) :
    (work w (.write m t) : Code X) = writeMsg m (work w (.give m t)) :=
  work_eq w (.write m t)

theorem work_give (m : Msg) (t : Task) :
    (work w (.give m t) : Code X) = release (work w (.take t)) :=
  work_eq w (.give m t)

@[simp] theorem work_blocked : (work w .blocked : Code X) = blocked :=
  work_eq w .blocked

end Worker

section Parent

variable (f : Tag → ℤ → Code X)

theorem bind_parent (p : Parent) (k : X → Code Y) :
    Tree.bind (parent f p) k = parent (fun a x => Tree.bind (f a x) k) p :=
  Proofs.bind_parent f p k

/-- Only the `finish` phase needs the hypothesis on the continuation. -/
theorem parent_ne_bot (p : Parent) (h : ∀ a x, f a x ≠ ⊥) : parent f p ≠ ⊥ :=
  Proofs.parent_ne_bot f p h

theorem parent_pick (a : Tag) (prev : Option ℤ) :
    parent f (.pick a prev) =
      chooseKey (fun t => parent f (.mint a t.1 (select prev t.2))) := rfl

theorem parent_mint (a : Tag) (x : ℤ) (c : Credit) :
    parent f (.mint a x c) =
      newLock (.credential c) (fun y => parent f (.fork a ⟨y, x, c⟩)) := rfl

theorem parent_fork (a : Tag) (w : Worker) :
    parent f (.fork a w) = spawn (.send wire w.id w.credit (a.1 + 1))
      (work w (.take (.start (decide (a.1 = 0)))))
      (parent f (.take (updated a w.id) w.key)) := rfl

theorem parent_take (a : Tag) (x : ℤ) :
    parent f (.take a x) = acquire wire (parent f (.look a x)) := rfl

theorem parent_look (a : Tag) (x : ℤ) :
    parent f (.look a x) =
      readMsg (fun m => if accepts a m then parent f (.give a x) else blocked) := rfl

theorem parent_give (a : Tag) (x : ℤ) :
    parent f (.give a x) = release (parent f (.finish (advance a) x)) := rfl

@[simp] theorem parent_finish (a : Tag) (x : ℤ) : parent f (.finish a x) = f a x := rfl

@[simp] theorem parent_blocked : parent f .blocked = blocked := rfl

end Parent

/-- Projection changes the returned state while the initial choice retains the private key. -/
theorem source_project (e : Entry) :
    Tree.bind (source e) (Tree.rmap project) = parent mapped (.pick e.1 (some e.2)) := by
  rw [source, bind_parent]
  simp only [Tree.ret_bind]
  rfl

theorem loopS_eq (a : Tag) (x : ℤ) : loopS a x = parent loopS (.pick a (some x)) := by
  rw [loopS, Tree.dagger_fix, source, bind_parent]
  simp only [Tree.ret_bind, Sum.elim_inr]
  rfl

theorem loopT_eq (a : Tag) (x : ℤ) : loopT a x = parent loopT (.pick a none) := by
  rw [loopT, Tree.dagger_fix, target, bind_parent]
  simp only [mapped, Tree.ret_bind, Sum.elim_inr]
  rfl

@[simp] theorem loopS_ne_bot (a : Tag) (x : ℤ) : loopS a x ≠ ⊥ := by
  rw [loopS_eq]
  exact (Tree.bot_ne_node _ _).symm

@[simp] theorem loopT_ne_bot (a : Tag) (x : ℤ) : loopT a x ≠ ⊥ := by
  rw [loopT_eq]
  exact (Tree.bot_ne_node _ _).symm

end SSA.LocalDivergence.Relay
