module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawForkJoin.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.HeapAlong.Thms
public import Silmaril.SSA.Krishnaswami.Std.Thr.Thms

/-! Neel Krishnaswami, *ssa-v2*, `notes/concurrent/invariant-safety.md` §1.3,
revision `a2ebf544f396e3308a97fe978015623e04822480`. See `NOTICES/KrishnaswamiSSA`.
These are independent Silmaril examples in the standard concurrent model. -/

@[expose] public section
noncomputable section

namespace SSA.Refinement.NaturalOrder

abbrev Program (A X : Type) [DecidableEq A] [Infinite A] :=
  Tree (thrSigF A (Std.Fml A) (Std.modelD16 A).sig).R X

namespace N7

variable {A : Type} [DecidableEq A] [Infinite A]

def emptyF (A : Type) : Std.Fml A := ⟨.emp, 0⟩

/-- The child diverges. The parent waits before returning the numeral. -/
def wait (n : ℕ) : Program A (Val A) :=
  Tree.node ⟨.inr .fork, (emptyF A, emptyF A)⟩
    (Sum.elim (fun a => Pool.joinN a (Tree.ret (.num n))) (fun _ => ⊥))

end N7
end SSA.Refinement.NaturalOrder
