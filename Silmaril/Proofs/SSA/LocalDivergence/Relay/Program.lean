module

public import Silmaril.SSA.LocalDivergence.Relay.Program.Defs
import Silmaril.SSA.Krishnaswami.Tree.DaggerLaws.Thms

/-!
# Sequencing relay programs

Neel Krishnaswami's tree iteration law for bind lets us change the return
type of a permanent worker. See NOTICES/KrishnaswamiSSA for attribution
and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay.Proofs

variable {X Y : Type}

private theorem bind_blocked (k : X → Code Y) : Tree.bind blocked k = blocked := by
  unfold blocked
  erw [Tree.bind_node]
  congr 1
  funext e
  cases e

private theorem bind_spawn (r : Formula) (c p : Code X) (k : X → Code Y) :
    Tree.bind (spawn r c p) k = spawn r (Tree.bind c k) (Tree.bind p k) := by
  unfold spawn
  erw [Tree.bind_node]
  congr 1
  funext e
  cases e <;> rfl

private theorem bind_chooseKey (f : ℤ × ℕ → Code X) (k : X → Code Y) :
    Tree.bind (chooseKey f) k = chooseKey (fun t => Tree.bind (f t) k) :=
  Tree.bind_node _ _ _

private theorem bind_newLock (r : Formula) (f : ℤ → Code X) (k : X → Code Y) :
    Tree.bind (newLock r f) k = newLock r (fun y => Tree.bind (f y) k) :=
  Tree.bind_node _ _ _

private theorem bind_readMsg (f : Msg → Code X) (k : X → Code Y) :
    Tree.bind (readMsg f) k = readMsg (fun m => Tree.bind (f m) k) :=
  Tree.bind_node _ _ _

private theorem bind_step (w : Worker) (f : Phase → Code X) (p : Phase) (k : X → Code Y) :
    Tree.bind (workerStep w f p) k = workerStep w (fun q => Tree.bind (f q) k) p := by
  cases p <;> simp only [workerStep, acquire, bind_readMsg, bind_newLock, writeMsg, release,
    Tree.bind_node, bind_blocked]

theorem work_eq (w : Worker) (p : Phase) :
    (work w p : Code X) = workerStep w (work w) p := by
  rw [work, Tree.dagger_fix, bind_step]
  simp only [Tree.ret_bind, Sum.elim_inr]

theorem bind_work (w : Worker) (p : Phase) (k : X → Code Y) :
    Tree.bind (work w p) k = work w p := by
  unfold work
  rw [Tree.dagger_bind]
  simp only [bind_step, Tree.ret_bind, Sum.elim_inr]

private theorem bind_ite (q : Prop) [Decidable q] (a b : Code X) (k : X → Code Y) :
    Tree.bind (if q then a else b) k = if q then Tree.bind a k else Tree.bind b k := by
  split <;> rfl

theorem bind_parent (f : Tag → ℤ → Code X) (p : Parent) (k : X → Code Y) :
    Tree.bind (parent f p) k = parent (fun a x => Tree.bind (f a x) k) p := by
  cases p <;> simp only [parent, bind_chooseKey, bind_newLock, acquire, bind_readMsg, release,
    Tree.bind_node, bind_spawn, bind_ite, bind_blocked, bind_work]

theorem parent_ne_bot (f : Tag → ℤ → Code X) (p : Parent) (h : ∀ a x, f a x ≠ ⊥) :
    parent f p ≠ ⊥ := by
  cases p with
  | finish a x => exact h a x
  | _ => exact (Tree.bot_ne_node _ _).symm

end SSA.LocalDivergence.Relay.Proofs
