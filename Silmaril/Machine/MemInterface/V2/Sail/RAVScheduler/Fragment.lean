module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Runs

/-! # A syntax check for reflection of arbitrary designated scheduler steps -/

@[expose] public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler

open Silmaril.X86.MemoryModel.Tso RaceUB InfiniteScheduler
variable {X : Type}

/-- A client can give a finite set of program points, or a recursive predicate. -/
abbrev Code (X : Type) := Bool → SchedulerRA.Tree X → Prop

/-- Check one layer of the *pinned* tree. A read must handle every byte.
Only the holder may release. Addresses must fit the actual x86 request. -/
def Admits (lock : Nat) (D : Finset Nat) (C : Code X) (held : Bool) :
    (a : Sig.Act) → (Sig.R a → SchedulerRA.Tree X) → Prop
  | ⟨.inl (.inl .read), a⟩, f =>
      held ∧ a ∈ D ∧ (∃ x : BitVec 64, x.toNat = a) ∧ ∀ b, C true (f (SchedulerRA.value b))
  | ⟨.inl (.inl .write), p⟩, f =>
      held ∧ p.1 ∈ D ∧ (∃ x : BitVec 64, x.toNat = p.1) ∧
        (∃ b, p.2 = SchedulerRA.value b) ∧ C true (f .unit)
  | ⟨.inr .acquire, k⟩, f => k = lock ∧ C true (f .unit)
  | ⟨.inr .release, k⟩, f => held ∧ k = lock ∧ C false (f .unit)
  | _, _ => False

def Closed (lock : Nat) (D : Finset Nat) (C : Code X) : Prop :=
  ∀ h a f, C h (SSA.Tree.node a f) → Admits lock D C h a f

variable [SSA.Nom.Nominal Nat X]

/-- The protocol's owner agrees with the installed SSA lock. All present
slots are active. Returned and bottom trees have no outgoing RAV step. -/
structure Ready (root lock : Nat) (C : Code X) (q : RawState X) : Prop where
  guarded : Invariant root lock q
  mutex : q.1.pool.lk.val lock = some (if q.2.owner lock = none then .free else .held)
  actors : ∀ i t, q.1.pool.tree i = some t → q.2.status (SSA.Pool.tid root i) = .active ∧
    ∃ h, C h t ∧ (h → q.2.owner lock = some (SSA.Pool.tid root i))

end Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler
