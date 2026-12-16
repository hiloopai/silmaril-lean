module

public import Silmaril.SSA.HeapLocal.Comm.Defs

import Silmaril.Proofs.SSA.HeapLocal.Comm

public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A : Type} [DecidableEq A] [Infinite A] {X Y : Obj A} {b : Bool}

theorem local_support (c : T b X) :
    supp (𝔸 := A) c = supp c.heap ∪ supp c.run :=
  Proofs.local_support c

theorem apart_runs (a : T b X) (c : T b Y) (s : Finset A) :
    a.run = Out.fail ∨ c.run = Out.fail ∨
    ∃ B x D y, a.run = Out.ok B x ∧ c.run = Out.ok D y ∧
      Disjoint B (supp y) ∧ Disjoint D (supp x) ∧
      Disjoint B (supp c.heap) ∧ Disjoint D (supp a.heap) ∧ Disjoint B s ∧ Disjoint D s :=
  Proofs.apart_runs a c s

/-- Both composites give the stated joint restriction, for every such pair of representatives. -/
theorem parallel_ok (p : tensor (T b X) (T b Y)) {B D : Finset A} {x : X} {y : Y}
    (ex : p.fst.run = Out.ok B x) (ey : p.snd.run = Out.ok D y)
    (hb : Disjoint B (supp y)) (hd : Disjoint D (supp x))
    (hB : Disjoint B (supp p.snd.heap)) (hD : Disjoint D (supp p.fst.heap)) :
    ∃ h : Disjoint (X.fp x).dom (Y.fp y).dom,
      (parallel b X Y p).run = Out.ok (B ∪ D) (pair x y h) ∧
      (reverse b X Y p).run = Out.ok (B ∪ D) (pair x y h) :=
  Proofs.parallel_ok p ex ey hb hd hB hD

/-- Either undefined input makes both orders undefined. -/
theorem parallel_fail (p : tensor (T b X) (T b Y)) (e : p.fst.run = Out.fail ∨ p.snd.run = Out.fail) :
    (parallel b X Y p).run = Out.fail ∧ (reverse b X Y p).run = Out.fail :=
  Proofs.parallel_fail p e

theorem commutative (b : Bool) (X Y : Obj A) : parallel b X Y = reverse b X Y :=
  Proofs.commutative b X Y

theorem symmetric (b : Bool) (X Y : Obj A) :
    (parallel b X Y).comp (map b (swap X Y)) =
      (swap (T b X) (T b Y)).comp (parallel b Y X) :=
  Proofs.symmetric b X Y

end Silmaril.SSA.HeapLocal
