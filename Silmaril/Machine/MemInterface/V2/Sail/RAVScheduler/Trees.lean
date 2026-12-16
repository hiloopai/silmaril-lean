module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Defs

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVScheduler.Trees

/-! # Translation of pending trees and their names -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler

open InfiniteScheduler
variable {X : Type}

theorem translate_read (a : Nat) (f : SSA.Val Nat → SchedulerRA.Tree X) :
    translate (SSA.Tree.node ⟨.inl (.inl .read), a⟩ f) =
      SSA.Tree.node (R := Later.R) ⟨.inl .read, a⟩ (fun r => translate (f r)) :=
  Proofs.translate_read a f

theorem translate_write (a : Nat × SSA.Val Nat) (f : PUnit → SchedulerRA.Tree X) :
    translate (SSA.Tree.node ⟨.inl (.inl .write), a⟩ f) =
      SSA.Tree.node (R := Later.R) ⟨.inl .write, a⟩ (fun r => translate (f r)) :=
  Proofs.translate_write a f

theorem translate_thread (k : SSA.ThrKind) (v : Sig.Arg (.inr k))
    (f : Sig.Ret (.inr k) → SchedulerRA.Tree X) :
    translate (SSA.Tree.node ⟨.inr k, v⟩ f) =
      SSA.Tree.node (R := Later.R) ⟨.inr k, v⟩ (fun r => translate (f r)) :=
  Proofs.translate_thread k v f

theorem translate_ret (x : X) :
    translate (SSA.Tree.ret x) = SSA.Tree.ret x :=
  Proofs.translate_ret x

variable [SSA.Nom.Nominal Nat X]

theorem translate_perm (π : SSA.Nom.FinPerm Nat) (t : SchedulerRA.Tree X) :
    π • translate t = translate (π • t) :=
  Proofs.translate_perm π t

theorem translate_supported {t : SchedulerRA.Tree X} (h : SSA.HasSupp t) :
    SSA.HasSupp (translate t) :=
  Proofs.translate_supported h

end Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler
