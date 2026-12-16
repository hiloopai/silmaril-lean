module

public import Silmaril.SSA.AssertionPowerset.Instructions.Defs
import Silmaril.Proofs.SSA.AssertionPowerset.Instructions.Laws

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset.Heap

open Silmaril.Relational.UB SSA.SepAlg

variable {L V X Y : Type} [DecidableEq L] {a b g w : Heap L V}

theorem union_cell {l : L} {v : V} :
    Union (cell l v) g w ↔ g.get l = none ∧ w = g.put l (some v) :=
  Proofs.union_cell

theorem grows_iff : Grows a b ↔ ∀ i, b.get i = none → a.get i = none :=
  Proofs.grows_iff

theorem op_exact (f : Op L V X) : Exact f.pre f.run :=
  Proofs.op_exact f

/-- (I2) Including the read ghost, and arbitrary old contents for write and free. -/
theorem op_valid (f : Op L V X) : Triple f.pre f.run f.post :=
  Proofs.op_valid f

theorem op_noFree (f : Op L V X) (hf : f.frees = false) : NoFree f.pre f.run :=
  Proofs.op_noFree f hf

theorem op_noAlloc (f : Op L V X) (hf : f.allocates = false) : NoAlloc f.pre f.run :=
  Proofs.op_noAlloc f hf

/-- (I3) For every pair except allocation versus deallocation, on separate preconditions. -/
theorem op_commutes (f : Op L V X) (g : Op L V Y) (h : f.Independent g) :
    Commutes (star f.pre g.pre) f.run g.run :=
  Proofs.op_commutes f g h

theorem alloc_free_dependent (l : L) (v : V) :
    ¬ Commutes (star {empty} (Set.range (cell l))) (alloc v) (free l) :=
  Proofs.alloc_free_dependent l v

theorem temporary_returns (v : V) (a : Heap L V) :
    temporary v a = Catastrophic.defined {p | a.get p.1 = none ∧ p.2 = a} :=
  Proofs.temporary_returns v a

theorem temporary_not_exact (l : L) (v : V) :
    ¬ Exact {empty} (temporary (L := L) v) :=
  Proofs.temporary_not_exact l v

end Silmaril.SSA.AssertionPowerset.Heap
