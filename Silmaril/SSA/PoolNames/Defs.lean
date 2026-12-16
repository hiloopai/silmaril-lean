module

public import Silmaril.SSA.Krishnaswami.Thread.Pool.Thms

/-! The unused lock in Neel Krishnaswami's *ssa-v2*, K2.
See [the notice](../../../NOTICES/KrishnaswamiSSA/README.md) for the original development
at `80df7eaef18731316a51ccf036a32b6eb662b033`. These examples are new. -/

@[expose] public section
namespace SSA.PoolNames

open Nom
universe u
variable (𝔸 : Type u) [DecidableEq 𝔸] (S : ActSig.{u})
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

/-- Allocate a lock and return its name. -/
noncomputable def allocate : Tree (thrSig 𝔸 S).R 𝔸 :=
  Tree.op (R := (thrSig 𝔸 S).R) ⟨.inr .newlock, PUnit.unit⟩

/-- The main thread is the only thread. It never consults the initial lock table. -/
noncomputable def pool (locks : FMap 𝔸 LockSt) : St 𝔸 S 𝔸 :=
  St.mk (Tree.fs 𝔸 (allocate 𝔸 S)) FMap.empty locks

/-- A single unused free lock. -/
noncomputable def unused (a : 𝔸) : St 𝔸 S 𝔸 :=
  pool 𝔸 S (FMap.empty.insert a .free)

/-- Start without locks, discard the first lock name and return the second. -/
noncomputable def twice : St 𝔸 S 𝔸 :=
  St.init (Tree.node ⟨.inr .newlock, PUnit.unit⟩ fun _ => allocate 𝔸 S)

end SSA.PoolNames
