module

public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Plan

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.MixedScheduler.Realize

/-! # Building actual typed Sail schedules
New proofs for Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler

open Silmaril.X86.MemoryModel.Tso RaceUB

variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat} {q r : State X}
  {es : List (Action Nat)}

variable {l z : Site X} {w y : Protocol.World Nat} {o n : Rights}

/-- Hide a private lock creation or destruction by a live thread. -/
theorem prepend_local {t : Nat} (st : Local root l t z) (live : w.status t = .active)
    (tail : Scheduled root ((z, o), w) es r) : Scheduled root ((l, o), w) es r :=
  Proofs.prepend_local st live tail

/-- Realize one addressable source turn with its actual protocol and ownership checks. -/
theorem prepend {a : Action Nat} (st : Issue root l a z) (tr : Transfer o a n)
    (ready : Ready w a y) (tail : Scheduled root ((z, n), y) es r) :
    Scheduled root ((l, o), w) (a :: es) r :=
  Proofs.prepend st tr ready tail

/-- Assemble the three independent paths into one typed Sail schedule. -/
theorem realize {xs : List (Action Nat)} (h : Execution (Issue root) l es z)
    (path : Execution Transfer o es n) (prot : Execution Ready w es y)
    (tail : Scheduled root ((z, n), y) xs r) : Scheduled root ((l, o), w) (es ++ xs) r :=
  Proofs.realize h path prot tail

end Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler
