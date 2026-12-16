module

public import Silmaril.SSA.HeapInterference.Pool

import Silmaril.Proofs.SSA.HeapInterference.Static

/-! # Fixed and moving frames
New proofs for Neel Krishnaswami’s *ssa-v2* §4.13. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.HeapInterference

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- In a fixed frame, recovery of an exact cell gives exactly the indicated result heap. -/
theorem fixed_refill (l : 𝔸) (p : Option ℕ) (n : ℕ) {h g w w' : Heap 𝔸}
    (hp : h ∈ (family l p).sat .unit) (hj : Join h g w)
    (hj' : Join (Heap.single l (.num n)) g w') :
    (model 𝔸).Mt.out (giveUp l p (takeBack l (some n) (Tree.ret .unit))) w =
      (model 𝔸).Mt.out (Tree.ret PUnit.unit) w' :=
  Proofs.fixed_refill l p n hp hj hj'

/-- Exact havoc is read-only with every compatible frame held fixed. -/
theorem fixed_readOnly (l : 𝔸) (n : ℕ) :
    (model 𝔸).Mt.Ro (giveUp l (some n) (takeBack l (some n) (Tree.ret .unit)))
      {Heap.single l (.num n)} :=
  Proofs.fixed_readOnly l n

/-- The same tree fails the moving-frame predicate used by concurrent discard. -/
theorem not_moving_readOnly (l : 𝔸) (n : ℕ) :
    ¬ (model 𝔸).Mt.psiRo PUnit {l}
      (giveUp l (some n) (takeBack l (some n) (Tree.ret .unit))) (Heap.single l (.num n)) :=
  Proofs.not_moving_readOnly l n

/-- In every fixed frame the write and refill agree on all old contents. -/
theorem fixed_write_refill (l : 𝔸) (n : ℕ) :
    (model 𝔸).Mt.Agree (store l n) (giveUp l none (takeBack l (some n) (Tree.ret .unit)))
      ((family l none).sat .unit) :=
  Proofs.fixed_write_refill l n

end SSA.HeapInterference
