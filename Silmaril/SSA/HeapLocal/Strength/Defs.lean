module

public import Silmaril.SSA.HeapLocal.Monad.Thms

/-! # Pairing a footprint with restricted results, heap note §4.3 -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A : Type} [DecidableEq A] [Infinite A] {X Y : Obj A} {b : Bool}

/-- A partial pairing. On the fresh representatives used by strength,
the footprints are always disjoint. -/
noncomputable def attach (x : X) (y : Y) : Out A (tensor X Y) :=
  if hd : Disjoint (X.fp x).dom (Y.fp y).dom then Out.ok ∅ (pair x y hd) else Out.fail

noncomputable def carry (p : tensor X (T b Y)) : Out A (tensor X Y) :=
  Out.bind p.snd.run (attach p.fst)

abbrev swap (X Y : Obj A) := (laws A (Heap A)).swap X Y
noncomputable abbrev reassoc (X Y Z : Obj A) := (laws A (Heap A)).reassoc X Y Z

end Silmaril.SSA.HeapLocal
