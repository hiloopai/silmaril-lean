module

public import Silmaril.SSA.RALockRegistry.Creation.Defs
import Silmaril.Proofs.SSA.RALockRegistry.Creation

/-! Live and destroyed registrations at a freshly bound name.
Neel Krishnaswami, Threads §§2–4. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.RALockRegistry

open Nom SepAlg RAModelBridge
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {root ℓ : A} {R : Std.Fml A}
  {h g : Heap A} {m : Memory A} {D B : Finset A}

/-- The syntax is supported by the names of the formula alone. -/
theorem create_support (destroy : Bool) (hR : supp R ⊆ D) :
    Supports (↑D : Set A) (create R destroy) :=
  Proofs.create_support destroy hR

theorem created_mono (R : Std.Fml A) (destroy : Bool) (D : Finset A) :
    Monotone (created R destroy D) :=
  Proofs.created_mono R destroy D

/-- Local safety for a whole named guard. SafeD.frame can add a private part. -/
theorem create_safe (destroy : Bool) (hR : supp R ⊆ D)
    {p : Part A (Heap A) (Std.Fml A)} (hp : p ∈ (Std.thr A).sem R) :
    (Std.model A).Mt.SafeD (Std.thr A).sem (created R destroy D) (fun _ => ∅) D (create R destroy) p :=
  Proofs.create_safe destroy hR hp

/-- Every name outside the reservation actually occurs. The table
distinguishes live from absent. Both paths retain the histories. -/
theorem create_exit (destroy : Bool) (hw : m.WF) (hj : Join h g m.heap) (hv : Sees m (.inl root) h)
    (hd : insert root (supp m.heap) ⊆ D) (hR : supp R ⊆ D) (hp : (h, emp) ∈ (Std.thr A).sem R)
    (hl : ℓ ∉ D) :
    let pub := m.publish root (.inr ℓ)
    ∃ d, Exits root (startKnown (create R destroy) m D) {ℓ} ℓ d ∧ d.known = insert ℓ D ∧
      d.pool.lk.val ℓ = (if destroy then none else some .free) ∧
      d.mem = (if destroy then pub.collect root (.inr ℓ) else pub) :=
  Proofs.create_exit destroy hw hj hv hd hR hp hl

end SSA.RALockRegistry
