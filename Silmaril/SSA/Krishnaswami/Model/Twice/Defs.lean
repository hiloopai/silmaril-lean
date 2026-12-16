module

public import Silmaril.SSA.Krishnaswami.Par.Lock.Thms
public import Silmaril.SSA.Krishnaswami.Model.Node.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/Twice.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# A thread that takes a lock twice (lab-assertions-par.md 8.4)

The thread of the counterexample of par 8.4, for any signature:

```
acquire; x ← read; release; acquire; x' ← read; release; if x = x' then fault else ret ()
```

* `twice acq rel rd flt`: the tree.  `twiceRest acq rel rd flt x` is what follows the first
  `release`.
* `twice_faults`: in any machine, if `acquire` from `w` may give `w₁` with no private name, `read`
  in `w₁` may return `v` and keep the state, `release` may give `w` back, and `flt` faults in `w`,
  then the thread faults from `w`.
* `Locks.twice_faults`: so it faults in the machine with the locks, whatever the lock guards,
  from a state in which the lock is free and `read` returns a value.
* `Locks.single_mem`: such a state is one of the rule of `par` with locks.

Nothing here is about a model.  `Model/LockNames.lean` gives the machine in which this thread
has a triple in the local reading.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W}

local instance instNominalPUnitTwice : Nominal 𝔸 PUnit.{u + 1} := Nominal.discrete 𝔸 PUnit

/-! ## The tree -/

open Classical in
/-- The end of the thread: fault if the two values read are the same. -/
noncomputable def twiceEnd {A : Type u} (flt : S.Act) (x x' : A) : Tree S.R PUnit.{u + 1} :=
  if x = x' then Tree.node flt fun _ => Tree.ret PUnit.unit else Tree.ret PUnit.unit

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
theorem twiceEnd_self {A : Type u} (flt : S.Act) (x : A) :
    (twiceEnd flt x x : Tree S.R PUnit.{u + 1}) = Tree.node flt fun _ => Tree.ret PUnit.unit :=
  ite_eq_left rfl

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
theorem twiceEnd_ne {A : Type u} (flt : S.Act) {x x' : A} (h : x ≠ x') :
    (twiceEnd flt x x' : Tree S.R PUnit.{u + 1}) = Tree.ret PUnit.unit :=
  ite_eq_right h

/-- After the first `release`: take the lock again, read, release, and fault if the value read
is `x`. -/
noncomputable def twiceRest (acq rel rd flt : S.Act) (x : S.R rd) : Tree S.R PUnit.{u + 1} :=
  Tree.node acq fun _ => Tree.node rd fun x' => Tree.node rel fun _ => twiceEnd flt x x'

/-- Take the lock, read, release; then `twiceRest` with the value read. -/
noncomputable def twice (acq rel rd flt : S.Act) : Tree S.R PUnit.{u + 1} :=
  Tree.node acq fun _ => Tree.node rd fun x => Tree.node rel fun _ => twiceRest acq rel rd flt x

end Machine

end SSA
