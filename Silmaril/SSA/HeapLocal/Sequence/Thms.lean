module

public import Silmaril.SSA.HeapLocal.Sequence.Defs

import Silmaril.Proofs.SSA.HeapLocal.Sequence

public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A U V W : Type} [DecidableEq A] [Infinite A] [Nominal A U] [Nominal A V] [Nominal A W]

theorem seq_ok {t : U → V → W} (ht : ∀ (π : FinPerm A) x y, π • t x y = t (π • x) (π • y))
    {c : Global A U} {d : Global A V} {B D s : Finset A} {u v w : Heap A} {x : U} {y : V}
    (hs : FunSupports (↑s : Set A) d.val) (hb : Disjoint B s) (hd : Disjoint D (supp x))
    (ex : c.val u = Out.ok B (v, x)) (ey : d.val v = Out.ok D (w, y)) :
    (seq c d t ht).val u = Out.ok (B ∪ D) (w, t x y) :=
  Proofs.seq_ok ht hs hb hd ex ey

variable {X Y : Obj A} {b : Bool}

/-- Both global orders produce exactly the framed parallel outcome on every extension. -/
theorem separate (p : tensor (T b X) (T b Y)) {c : Global A X} {d : Global A Y}
    (hc : Realises c p.fst) (hd : Realises d p.snd) (g : Heap A) (hg : Disjoint p.fp.dom g.dom) :
    (leftFirst c d).val (p.fp.union g) = framePair (parallel b X Y p).run g ∧
    (rightFirst c d).val (p.fp.union g) = framePair (parallel b X Y p).run g :=
  Proofs.separate p hc hd g hg

theorem separate_total (p : tensor (T false X) (T false Y)) {c : Global A X} {d : Global A Y}
    (hc : Realises c p.fst) (hd : Realises d p.snd) (g : Heap A) (hg : Disjoint p.fp.dom g.dom) :
    (leftFirst c d).val (p.fp.union g) = (rightFirst c d).val (p.fp.union g) ∧
    (leftFirst c d).val (p.fp.union g) ≠ Out.fail :=
  Proofs.separate_total p hc hd g hg

end Silmaril.SSA.HeapLocal
