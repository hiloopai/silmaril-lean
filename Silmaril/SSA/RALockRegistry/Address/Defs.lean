module

public import Silmaril.SSA.RALockRegistry.Contracts.Thms
public import Silmaril.SSA.RALockRegistry.Support.Thms

/-! A fresh guarded location need not be the lock name or its view key.
Neel Krishnaswami, Threads §§2–4 and Parallel §9.4(d).
See NOTICES/KrishnaswamiSSA and the topic guide. -/

@[expose] public section

namespace SSA.RALockRegistry

open Nom SepAlg RAModelBridge
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {root ℓ x : A}
  {v : Val A} {m : Memory A} {D B : Finset A}

/-- Register a lock guarding x. Return x, independently of the lock ID. -/
noncomputable def guardAddress (n : ℕ) (x : A) : (Std.thr A).Tr A :=
  Tree.node ⟨.inr .newlock, ⟨.ptAny x, n⟩⟩ fun _ => Tree.ret x

/-- The invariant itself mentions a program-generated name. -/
noncomputable def allocateGuard (v : Val A) (n : ℕ) : (Std.thr A).Tr A :=
  Tree.node ⟨.inl (.inl .alloc), v⟩ (guardAddress (A := A) n)

/-- A private address and a distinct private lock ID, both known after
registration. The full token names the allocated location. -/
def guarded (n : ℕ) (D E : Finset A) : Set (A × Part A (Heap A) (Std.Fml A)) :=
  {z | z.1 ∉ D ∧ z.1 ∈ E ∧ ∃ ℓ ∉ insert z.1 D, ℓ ∈ E ∧
    z.2 = cell (Heap A) ℓ (LCell.full false ⟨.ptAny z.1, n⟩)}

/-- Forget the final knowledge while retaining the full plain token,
freshness for D and the guarded location. -/
def guardToken (n : ℕ) (D : Finset A) : Set (A × Part A (Heap A) (Std.Fml A)) :=
  {z | z.1 ∉ D ∧ ∃ ℓ ∉ insert z.1 D, z.2 = cell (Heap A) ℓ (LCell.full false ⟨.ptAny z.1, n⟩)}

end SSA.RALockRegistry
