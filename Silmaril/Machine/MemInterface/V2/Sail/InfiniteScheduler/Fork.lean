module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Code
public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Programs

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.InfiniteScheduler.Fork

/-! # The pinned lock program
New proofs for Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler

open _root_.SSA _root_.SSA.Ref
open RaceUB
open MixedScheduler (Site site)

/-- One region operation and its actual continuation. -/
theorem den_op {Γ : Ctx SSA.Std.sig} {l : SSA.Std.sig.LTy}
    (f : SSA.Std.sig.EOp) (v : Tm SSA.Std.sig .pure Γ (SSA.Std.sig.esrc f))
    (r : CTm (SSA.Std.thr Nat) (SSA.Std.sig.etrg f :: Γ) l .reg) (γ : (SSA.Std.model Nat).env Γ) :
    (CTm.op f v r).den γ =
      SSA.Tree.node (⟨.inl (.inl f), (SSA.Std.model Nat).val v γ⟩ :
        (thrSigF Nat (SSA.Std.thr Nat).Fml (SSA.Std.model Nat).sig).Act) fun b => r.den (γ, b) :=
  Proofs.den_op f v r γ

/-- The two branches of the pinned program respect the same mutex for every reply. -/
theorem fork_protected (a k : Nat) : Protected k false (forkTree a k) :=
  Proofs.fork_protected a k

/-- The first source node allocates the byte, then exposes the actual newlock and fork trees. -/
theorem prog2_erased :
    MixedScheduler.lockStart.pool.tree Thr.main =
      some (SSA.Tree.node ⟨.inl (.inl .alloc), Val.num 0⟩ entryTree) :=
  Proofs.prog2_erased

end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler
