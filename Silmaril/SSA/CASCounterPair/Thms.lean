module

public import Silmaril.SSA.CASCounterPair.Defs
public import Silmaril.SSA.CASCounterPair.Schedule.Thms
import Silmaril.Proofs.SSA.CASCounterPair.Returns
import Silmaril.Proofs.SSA.CASCounterPair.Total

/-! Silmaril results about two threads using Neel Krishnaswami's original increment. -/

public section
namespace SSA.CASCounterPair

open Nom RAV
open Atomic hiding IFml IFam isem iapp
open CASUse
variable {A : Type} [DecidableEq A] [Infinite A]

/-- Each contender runs with a half token. Join restores the full token. -/
theorem shared {s : Finset A} {l : A} (hl : l ∈ s) :
    Protocols.ATriple isem iapp s (atTok (IFml A) 1 l IFam.counter) (contend l)
      (fun _ => atTok (IFml A) 1 l IFam.counter) :=
  Proofs.shared hl

/-- Closed protocol triple from the empty resource. -/
theorem triple :
    Protocols.ATriple isem iapp ∅ (vpure A (IFam A) (IFml A) True) (client A)
      (fun _ V => {p | ∃ l, p ∈ atTok (IFml A) 1 l IFam.counter V}) :=
  Proofs.triple

theorem not_faults (m : Mem A) (V : RA.View A) :
    ¬ RPoolFaults (Atomic.mach A) (St.init (program A), Views.init V) m :=
  CASUse.closed_not_faults triple m V

open Silmaril.SSA.MixedSCBounds
variable {m n : Mem A} {V U : RA.View A} {h g : Heap A} {B : Finset A} {x : Val A} {d : ℕ}

/-- Total even under adversarial choice of the next legal RA pool step. -/
theorem ra_total (m : Mem A) (V : RA.View A) :
    ¬ RPoolFaults (Atomic.mach A) (St.init (program A), Views.init V) m ∧
    ¬ RPoolDeadlocks9BA (Atomic.mach A) (St.init (program A), Views.init V) m ∧
    ¬ RPoolDiverges (Atomic.mach A) (St.init (program A), Views.init V) m :=
  Proofs.ra_total m V

theorem sc_total (h : Heap A) :
    ¬ (strong A).PoolFaults (St.init (program A)) h ∧
    ¬ (strong A).PoolDeadlocks (St.init (program A)) h ∧
    ¬ (strong A).PoolDiverges (St.init (program A)) h :=
  Proofs.sc_total h

/-- Six steps for every input, every admissible pair of fresh names, every
positive allocation timestamp and either parent return. -/
theorem ra_exitsN_iff :
    RPoolExitsN9BA (Atomic.mach A) d (St.init (program A), Views.init V) m B x U n ↔
      d = 6 ∧ RAOutcome m V B x U n :=
  Proofs.ra_exitsN_iff

theorem sc_exitsN_iff :
    (strong A).PoolExitsN d (St.init (program A)) h B x g ↔ d = 6 ∧ SCOutcome h B x g :=
  Proofs.sc_exitsN_iff

theorem ra_exitsV_iff :
    RPoolExitsV (Atomic.mach A) (St.init (program A), Views.init V) m B x U n ↔ RAOutcome m V B x U n :=
  Proofs.ra_exitsV_iff

theorem ra_exits_iff :
    RPoolExits (Atomic.mach A) (St.init (program A), Views.init V) m B x n ↔ ∃ U, RAOutcome m V B x U n :=
  ⟨fun r => r.exitsV.imp fun _ e => ra_exitsV_iff.1 e, fun ⟨_, h⟩ => (ra_exitsV_iff.2 h).exits⟩

theorem sc_exits_iff :
    (strong A).PoolExits (St.init (program A)) h B x g ↔ SCOutcome h B x g :=
  Proofs.sc_exits_iff

/-- All old histories, including their publications, are unchanged. -/
theorem RAOutcome.heap (post : RAOutcome m V B x U n) :
    ∃ l a, B = {l, a} ∧ l ∉ supp m ∪ supp V ∧ a ∉ insert l (supp m ∪ supp V) ∧
      m.val l = none ∧ (erase n).val l = some (.num 2) ∧ ∀ b ≠ l, n.val b = m.val b :=
  Proofs.heap post

/-- From every initial memory and view, there are actual RA runs for
both outcomes, and no other result. -/
theorem ra_returns_iff (m : Mem A) (V : RA.View A) :
    (∃ B n, RPoolExits (Atomic.mach A) (St.init (program A), Views.init V) m B x n) ↔
      x = .num 0 ∨ x = .num 1 :=
  Proofs.ra_returns_iff m V

theorem sc_returns_iff (h : Heap A) :
    (∃ B g, (strong A).PoolExits (St.init (program A)) h B x g) ↔
      x = .num 0 ∨ x = .num 1 :=
  Proofs.sc_returns_iff h

/-- Project returning runs of this client to last values, retaining the
step count and literal names. A strong SC run lifts exactly when its
names are also fresh for the initial RA memory and view. -/
theorem project_iff :
    (∃ U n, RPoolExitsN9BA (Atomic.mach A) d (St.init (program A), Views.init V) m B x U n ∧ erase n = g) ↔
      (strong A).PoolExitsN d (St.init (program A)) (erase m) B x g ∧ Disjoint B (supp m ∪ supp V) :=
  Proofs.project_iff

end SSA.CASCounterPair
