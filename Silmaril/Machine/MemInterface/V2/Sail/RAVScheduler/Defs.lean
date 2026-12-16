module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.Sched.Thms

/-! # Sail turns at Neel Krishnaswami's later RA scheduler

New bridge between *ssa-v2* at 80df7ea and 418a92e. See the accompanying README.
-/

@[expose] public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler

open _root_.SSA (Thr St)
open Silmaril.X86.MemoryModel.Tso RaceUB InfiniteScheduler

noncomputable section

abbrev Later := SSA.thrSig Nat (SSA.Std.asigD16 Nat)
abbrev Tree (X : Type) := SSA.Tree Later.R X
variable {X : Type}

/-- One layer of the adapter. Ghost nodes have no ordinary RAV image.
An unsupported base node cuts off the translation. -/
def layer : (a : Sig.Act) → (Sig.R a → SchedulerRA.Tree X) → Tree (X ⊕ SchedulerRA.Tree X)
  | ⟨.inl (.inl .read), a⟩, f => SSA.Tree.node ⟨.inl .read, a⟩ fun r => SSA.Tree.ret (.inr (f r))
  | ⟨.inl (.inl .write), a⟩, f => SSA.Tree.node ⟨.inl .write, a⟩ fun r => SSA.Tree.ret (.inr (f r))
  | ⟨.inr k, a⟩, f => SSA.Tree.node ⟨.inr k, a⟩ fun r => SSA.Tree.ret (.inr (f r))
  | _, _ => ⊥

def body (t : SchedulerRA.Tree X) : Tree (X ⊕ SchedulerRA.Tree X) :=
  t.elim (fun x => SSA.Tree.ret (.inl x)) layer ⊥

/-- Guarded unfolding retains all replies including in recursive programs. -/
def translate (t : SchedulerRA.Tree X) : Tree X := SSA.Tree.dagger body t

abbrev Pool (X : Type) [SSA.Nom.Nominal Nat X] := St Nat (SSA.Std.asigD16 Nat) X

variable [SSA.Nom.Nominal Nat X]

/-- Actual trees at the same IDs, with the same lock and lifecycle tables. -/
structure Matches (s : SSA.RAModelBridge.Scheduler Nat X) (r : Pool X) : Prop where
  trees : ∀ i, r.tree i = (s.tree i).map translate
  locks : r.lk = s.lk
  modes : ∀ a, r.mode a = s.mode a

end
end Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler
