module

public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Defs

/-! # Labelled witnesses in the two SSA machines
See `NOTICES/KrishnaswamiSSA` for Neel Krishnaswami's pinned scheduler. -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler

open RaceUB
variable {X : Type} [SSA.Nom.Nominal Nat X]

abbrev Source (X : Type) [SSA.Nom.Nominal Nat X] := SSA.RAModelBridge.Config Nat X

/-- One step in the RA extension and one step of the original pool, with identical names. -/
def Both (root : Nat) (c : Source X) (B : Finset Nat) (d : Source X) : Prop :=
  SSA.RAModelBridge.Step root c B d ∧
    (SSA.Std.model Nat).Mt.PoolStep c.pool c.mem.heap B d.pool d.mem.heap

/-- Exact update in the RA extension. Thread and lock views live in distinct namespaces. -/
noncomputable def update (m : SSA.RAModelBridge.Memory Nat) (t : Nat) :
    Sync Nat → SSA.RAModelBridge.Memory Nat
  | .spawn a => m.publish t (.inl a)
  | .join a => m.collect t (.inl a)
  | .acquire k => m.collect t (.inr k)
  | .release k => m.publish t (.inr k)
  | .finish => m

def Turn (root : Nat) (c : Source X) (a : Action Nat) (B : Finset Nat) (d : Source X) : Prop :=
  Issue root (site c) a (site d) ∧
  match a with
  | .mem e => B = ∅ ∧ Both root c B d ∧ SchedulerRA.turn root c e d
  | .sync _ .finish => B = ∅ ∧ c = d
  | .sync t op => Both root c B d ∧ d.mem = update c.mem t op

/-- Silent lock lifetime steps still count towards the nominal binder. -/
inductive Path (root : Nat) : Source X → List (Action Nat) → Finset Nat → Source X → Prop
  | nil (c) : Path root c [] ∅ c
  | localStep {c d f t B D es} : Local root (site c) t (site d) → Both root c B d →
      Path root d es D f → Path root c es (B ∪ D) f
  | visible {c d f a B D es} : Turn root c a B d →
      Path root d es D f → Path root c (a :: es) (B ∪ D) f

/-- A word needs only live bytes. Correct source programs discharge this dynamically. -/
def Mapped (w : SSA.Heap Nat) (es : List (Action Nat)) : Prop :=
  ∀ e, .mem e ∈ es → SchedulerRA.mapped w e

end Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler
