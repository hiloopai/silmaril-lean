module

public import Silmaril.SSA.RALockTranslation.Move.Thms
import Silmaril.Proofs.SSA.RALockTranslation.Transit

/-! Executions of individual reserved transfers in Neel Krishnaswami's
named RA lock machine. See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A Srt L : Type} [DecidableEq A] [Infinite A]
  {El : Srt → Type} [∀ i, Nominal A (El i)] [DecidableEq L]
  {g : Registry A L El} {i : L} {τ l n : A} {U T : View A} {F : Finset L} {B : Finset A}
  {w : WStore A (Val A)} {z : WStore A (Val A) × Free L}

/-- Split an exit after its first atomic operation, retaining both binder sets. -/
theorem named_op_first {X : Type} [Nominal A X] {a : (raLockSig A (Val A) El).Act}
    {k : (raLockSig A (Val A) El).R a → Tree (raLockSig A (Val A) El).R X} {x : X}
    {u : WStore A (Val A) × Free L}
    (e : (lockMachine g.locks).Exits ((Tree.op a).bind k) u B x z) :
    ∃ b y C D, (lockMachine g.locks).Step (Tree.op a) u C (Tree.ret b) y ∧
      (lockMachine g.locks).Exits (k b) y D x z ∧ B = C ∪ D :=
  Proofs.named_op_first e

/-- A fork followed by join of its reply yields a copy between two existing views. -/
theorem copyJoin_steps {C : Finset A} {p q : WStore A (Val A)}
    (h : (raW A (Val A)).Step (Tree.op ⟨RKind.fork, τ⟩) w B (Tree.ret n) p)
    (k : (raW A (Val A)).Step (Tree.op ⟨RKind.join, (l, n)⟩) p C (Tree.ret ()) q) :
    ∃ U T, w.val.val τ = some (.view U) ∧ w.val.val l = some (.view T) ∧
      B = {n} ∧ C = ∅ ∧ CopyJoin τ l w n q :=
  Proofs.copyJoin_steps h k

/-- Every exit of an actual acquisition removes the free bit and
merges the lock view into the caller. Both views were present. -/
theorem borrow_exit (e : (lockMachine g.locks).Exits (borrow (g.family i) (g.key i) τ)
    (w, Free.some F) B () z) :
    i ∈ F ∧ z.2 = Free.some (F.erase i) ∧ ∃ U T n, w.val.val (g.key i) = some (.view U) ∧
      w.val.val τ = some (.view T) ∧ B = {n} ∧ CopyJoin (g.key i) τ w n z.1 :=
  Proofs.borrow_exit e

/-- Every release merges into the reserved view and sets the bit.
The global release does not check that the bit was absent. -/
theorem return_exit {b : El (g.sort i)}
    (e : (lockMachine g.locks).Exits (returnLock (g.family i) (g.key i) τ) (w, Free.some F) B b z) :
    b = g.index i ∧ z.2 = Free.some (insert i F) ∧ ∃ U T n, w.val.val τ = some (.view U) ∧
      w.val.val (g.key i) = some (.view T) ∧ B = {n} ∧ CopyJoin τ (g.key i) w n z.1 :=
  Proofs.return_exit e

/-- A free bit and both views suffice. The temporary binder
can avoid any further finite set. -/
theorem borrow_exists (hi : i ∈ F)
    (hu : w.val.val (g.key i) = some (.view U)) (ht : w.val.val τ = some (.view T)) (D : Finset A) :
    ∃ n z, Disjoint {n} D ∧ (lockMachine g.locks).Exits (borrow (g.family i) (g.key i) τ)
      (w, Free.some F) {n} () z :=
  Proofs.borrow_exists hi hu ht D

/-- Global release with any initial free bits, choosing a binder
apart from both the requested names and the exhale continuation. -/
theorem return_exists (hu : w.val.val τ = some (.view U))
    (ht : w.val.val (g.key i) = some (.view T)) (D : Finset A) :
    ∃ n z, Disjoint {n} D ∧ (lockMachine g.locks).Exits (returnLock (g.family i) (g.key i) τ)
      (w, Free.some F) {n} (g.index i) z :=
  Proofs.return_exists hu ht D

end SSA.RALockTranslation
