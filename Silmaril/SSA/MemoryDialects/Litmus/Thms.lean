module

public import Silmaril.SSA.MemoryDialects.Litmus.Defs
import Silmaril.Proofs.SSA.MemoryDialects.Litmus

/-! # Distinguishing observations and a safe handoff -/

public section
namespace Silmaril.SSA.MemoryDialects

theorem replay_iff {V : Type} [DecidableEq V] {s s' : World V} {es : List (Event V)} :
    s.replay? es = some s' ↔ (sc V).Path s es s' :=
  Proofs.SSA.MemoryDialects.replay_iff

namespace Litmus

theorem setup : (sc Nat).Path start forks pool := replay_iff.mp rfl

/-- Here the negative result ranges over all program-order shuffles. -/
theorem sb_no_sc {es : List (Event Nat)} (shuffle : Semantics.Brookes.Shuffle left right es) :
    ¬ (scObs pool).feasible es :=
  Proofs.SSA.MemoryDialects.Litmus.sb_no_sc shuffle

theorem sb_tso : ∃ last, (tsoObs pool).result sb last ∧ ¬ (scObs pool).completed .writes sb last :=
  Proofs.SSA.MemoryDialects.Litmus.sb_tso

/-- Here the order of the two observers is part of the observation. -/
theorem split_no_tso : ¬ (tsoObs pool).feasible splitRead :=
  Proofs.SSA.MemoryDialects.Litmus.split_no_tso

theorem split_ra : (raObs pool).result splitRead (pool.put 0 1) ∧
    ¬ (tsoObs pool).completed .writes splitRead (pool.put 0 1) :=
  Proofs.SSA.MemoryDialects.Litmus.split_ra

/-- Reading a release imports its prior stores to other addresses. -/
theorem messagePassing_no_ra : ¬ (raObs pool).feasible messagePassing :=
  Proofs.SSA.MemoryDialects.Litmus.messagePassing_no_ra

theorem full_only (last : World Nat) :
    fullUB pool invented last ∧ ¬ (raObs pool).completed .writes invented last :=
  Proofs.SSA.MemoryDialects.Litmus.full_only last

/-- With the base and mixed inclusions this separates every vertical edge. -/
theorem ww_only : (scObs pool).completed .writes writers start ∧
    ¬ (raObs pool).result writers start :=
  Proofs.SSA.MemoryDialects.Litmus.ww_only

theorem handoff_owned (v : Nat) :
    Owns (fun _ => .thread 0) (handoff v) (fun _ => .thread 0) :=
  Proofs.SSA.MemoryDialects.Litmus.handoff_owned v

theorem handoff_ok : ∃ last, (scObs start).result (handoff 8) last ∧ last.heap 3 = some 9 ∧
    last.control.done :=
  Proofs.SSA.MemoryDialects.Litmus.handoff_ok

theorem handoff_no_stale (last : World Nat) : ¬ fullUB start (handoff 7) last :=
  Proofs.SSA.MemoryDialects.Litmus.handoff_no_stale last

end Litmus
end Silmaril.SSA.MemoryDialects
