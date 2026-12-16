module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Fragment

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVScheduler.Preserve

/-! # Syntactic safety at every program point -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler

open _root_.SSA (Thr St)
open SSA.Pool (tid)
open Silmaril.X86.MemoryModel.Tso RaceUB InfiniteScheduler
variable {X : Type} [SSA.Nom.Nominal Nat X] {root lock : Nat}
  {z : Tick}

variable {C : Code X} {x y : RawState X} {i : Thr Nat} {D : Finset Nat}

/-- The finite syntax check persists on arbitrary replies in the installed fragment. -/
theorem preserve (check : Closed lock D C) (ready : Ready root lock C x)
    (go : (Protocol.schedule (raw root)).Tr x z y) (ok : Allowed lock D z) :
    Ready root lock C y :=
  Proofs.preserve check ready go ok

/-- Finish acknowledges a returned slot without advancing the SSA pool.
Every other possible tick of this syntax is covered. -/
theorem allowed_or_finish (check : Closed lock D C) (ready : Ready root lock C x)
    (go : (Protocol.schedule (raw root)).Tr x z y) :
    Allowed lock D z ∨ ∃ i t, x.1.pool.tree i = some t ∧ SSA.Ended t ∧
      z = .effect (tid root i) (.sync (tid root i) .finish) :=
  Proofs.allowed_or_finish check ready go

end Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler
