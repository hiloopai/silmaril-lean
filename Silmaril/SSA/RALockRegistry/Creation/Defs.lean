module

public import Silmaril.SSA.RALockRegistry.Contracts.Thms

/-! Live and destroyed registrations at a freshly bound name.
Neel Krishnaswami, Threads §§2–4. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.RALockRegistry

open Nom SepAlg RAModelBridge
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {root ℓ : A} {R : Std.Fml A}
  {h g : Heap A} {m : Memory A} {D B : Finset A}

/-- Return the newly generated name, optionally destroying its lock first. -/
noncomputable def finishLock (destroy : Bool) (ℓ : A) : (Std.thr A).Tr A :=
  if destroy then Tree.node ⟨.inr .destroy, ℓ⟩ (fun _ => Tree.ret ℓ) else Tree.ret ℓ

/-- R may use names and may describe any standard precise resource. -/
noncomputable def create (R : Std.Fml A) (destroy : Bool) : (Std.thr A).Tr A :=
  Tree.node ⟨.inr .newlock, R⟩ (finishLock (A := A) destroy)

/-- The fresh name stays known in either case. A live lock gives a
full plain token. Destruction exchanges that token for the resource. -/
def created (R : Std.Fml A) (destroy : Bool) (D E : Finset A) :
    Set (A × Part A (Heap A) (Std.Fml A)) :=
  {z | z.1 ∉ D ∧ z.1 ∈ E ∧ if destroy then z.2 ∈ (Std.thr A).sem R
    else z.2 = cell (Heap A) z.1 (LCell.full false R)}

end SSA.RALockRegistry
