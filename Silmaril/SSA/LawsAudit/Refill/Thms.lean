module

public import Silmaril.SSA.LawsAudit.Refill.Defs
public import Silmaril.SSA.HeapInterference.Trees
import Silmaril.Proofs.SSA.LawsAudit.Refill.Thms

/-!
# An available inhale can still take a vacated cell

New proof of Neel Krishnaswami's *ssa-v2*, `notes/concurrent/syntax.md`
§3.10, following Silmaril's `HeapInterference.interference` with the
disjunctive assertion from the note. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.LawsAudit.Refill

open Nom Ref SSA.Std HeapInterference SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- From every whole heap, a fresh key witnesses the second disjunct. -/
theorem available : (eitherCell 𝔸).Avail :=
  Proofs.available

/-- Total typing from emp. The exit retains the existential cell. -/
theorem typed : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot
    (.arr .unit (liftA (thr 𝔸) (eitherCell 𝔸).ex).wk Fx.one) (peer 𝔸) .emp
    (Fx.none.both Fx.one)) :=
  Proofs.typed

theorem den_peer (l : 𝔸) : (peer 𝔸).den (PUnit.unit, l) = Tree.thrF (ready l).1 :=
  Proofs.den_peer l

/-- The parent gives up its cell, the available peer takes it and returns,
and the parent's pending inhale blocks. No fresh name or external frame is needed. -/
theorem blocked (l : 𝔸) (v : Val 𝔸) (n : ℕ) :
    let k := takeBack l (some n) (Tree.ret .unit)
    (model 𝔸).Mt.ARuns (opponent 𝔸) (insert l (supp v)) (giveUp l none k) (Heap.single l v)
      (ready l) ∅ ∅ k emp (holding l) ∧
    (model 𝔸).Mt.Blocked k (Heap.single l (.num 0)) :=
  Proofs.blocked l v n

end SSA.LawsAudit.Refill
