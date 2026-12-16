module

public import Silmaril.SSA.Krishnaswami.Std.HeapAlong.Thms
public import Silmaril.SSA.NonblockingPaths.Op.Thms

/-!
# Ownership in Neel Krishnaswami's standard heap

Tests of *ssa-v2*, concurrent A5 and equations §§4.7–4.8.
The trees use the original model. The two-state observer is new to this
formalization. See `NOTICES/KrishnaswamiSSA` for the source revision.
-/

@[expose] public section

namespace SSA.HeapOwnership

open Nom SepAlg SSA.Std

variable {A : Type} [DecidableEq A] [Infinite A]

/-- Two writes to the same key. The second write supplies the result. -/
noncomputable def writes (l : A) (v w : Val A) : (model A).T PUnit :=
  (writeT l v).bind fun _ => writeT l w

/-- Exhale the exact cells at `l` and `m` in that order. -/
noncomputable def exhales (l : A) (v : Val A) (m : A) (w : Val A) :
    (model A).T (PUnit × PUnit) :=
  ((model A).exhale .unit (ptF l v)).bind fun x =>
    ((model A).exhale .unit (ptF m w)).bind fun y => Tree.ret (x, y)

/-- Exchange the actions and retain the original result order. -/
noncomputable def exhalesRev (l : A) (v : Val A) (m : A) (w : Val A) :
    (model A).T (PUnit × PUnit) :=
  ((model A).exhale .unit (ptF m w)).bind fun y =>
    ((model A).exhale .unit (ptF l v)).bind fun x => Tree.ret (x, y)

/-- Exhale the cell regardless of its contents and return the fixed value `u`. -/
noncomputable def weakExhale {X : Type} (l : A) (u : X) : (model A).T X :=
  (exhaleAnyT l).bind fun _ => Tree.ret u

/-- Havoc the exact cell before exhaling the weaker predicate. -/
noncomputable def havocExhale {X : Type} (l : A) (v : Val A) (u : X) : (model A).T X :=
  ((model A).havocT (ptF l v)).bind fun _ => weakExhale l u

/-- The sole move goes from the empty frame to `g`, making no names. -/
def takeFrame (g : Heap A) : Env A (Heap A) where
  Q := Bool
  frame q := if q then g else emp
  move q N acc q' := q = false ∧ N = ∅ ∧ acc = true ∧ q' = true

instance (g : Heap A) : MulAction (FinPerm A) (takeFrame g).Q where
  smul _ q := q
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

end SSA.HeapOwnership
