module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Programs

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVScheduler.Outcomes

/-! # Returns, divergence, enabled turns and hidden clock changes -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler

open Silmaril.X86.MemoryModel.Tso RaceUB InfiniteScheduler
open SchedulerRA (value agrees)
variable {X : Type} [SSA.Nom.Nominal Nat X] {root lock : Nat}
  {c d : Config X} {u v : Mem}

variable {C : Code X} {x y : RawState X} {ts : List Tick}

theorem enabled_iff (check : Closed lock c.mem.dom C) (ready : Ready root lock C x)
    (init : Aligned root lock x u c) :
    (∃ B s m, SSA.RAV.RPoolStep (SSA.RAV.mach Nat) c.control c.mem B s m) ↔
      ∃ z y v, Allowed lock c.mem.dom z ∧ (Protocol.schedule (raw root)).Tr x z y ∧
        lift Protocol.step u z v :=
  Proofs.enabled_iff check ready init

/-- Identical return value and termination of every present thread. -/
theorem done_iff {σ : SSA.RAModelBridge.Scheduler Nat X} {τ : Pool X} (h : Matches σ τ) (r : X) :
    τ.Done r ↔ σ.Done r :=
  Proofs.done_iff h r

theorem path_exit {r : X} (path : Path root lock x u c ts y v d) (done : y.1.pool.Done r) :
    SSA.RAV.RPoolExits (SSA.RAV.mach Nat) c.control c.mem ∅ r d.mem :=
  Proofs.path_exit path done

/-- Every prior message of the written cell disappears. The surviving
entry has a strictly later local time. -/
theorem write_replaces {a : Nat} {b : Byte} {m n : SSA.RAV.Mem Nat} {V W : SSA.RA.View Nat}
    {old : SSA.RAV.Hist Nat} (cell : m.val a = some ⟨old⟩)
    (st : SSA.RAF.CompactStep m V (.write a (value b)) n W) :
    ∃ h : SSA.RAV.Hist Nat, n.val a = some ⟨h⟩ ∧ old.lastTs < h.lastTs ∧
      ∀ k, old.msg k ≠ none → h.msg k = none :=
  Proofs.write_replaces cell st

/-- All concrete exits are accounted for, with the same returned value and
final RAV memory. The initial and final aligned states give the byte observations. -/
theorem exits_iff {B : Finset Nat} {r : X} {n : SSA.RAV.Mem Nat}
    (check : Closed lock c.mem.dom C) (ready : Ready root lock C x) (init : Aligned root lock x u c) :
    SSA.RAV.RPoolExits (SSA.RAV.mach Nat) c.control c.mem B r n ↔
      B = ∅ ∧ ∃ ts y v d, Path root lock x u c ts y v d ∧ y.1.pool.Done r ∧ d.mem = n :=
  Proofs.exits_iff check ready init

/-- If the program points exclude bottom and finish acknowledgements,
RAV divergence is exactly existence of an infinite raw weak execution. -/
theorem diverges_iff (check : Closed lock c.mem.dom C) (ready : Ready root lock C x)
    (init : Aligned root lock x u c) (ongoing : ∀ h t, C h t → ¬ SSA.Ended t)
    (live : ∀ h t, C h t → t ≠ ⊥) (b : RaceLadder.Model) :
    SSA.RAV.RPoolDiverges (SSA.RAV.mach Nat) c.control c.mem ↔
      ∃ q k, q 0 = x ∧ RawRuns b root q k u :=
  Proofs.diverges_iff check ready init ongoing live b

end Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler
