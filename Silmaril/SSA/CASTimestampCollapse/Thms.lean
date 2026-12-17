module

public import Silmaril.SSA.CASTimestampCollapse.Defs
public import Silmaril.SSA.CASTimestampCollapse.Examples.Thms
public import Silmaril.SSA.KrishnaswamiRuns.RA.RelabelPool.Thms
import Silmaril.Proofs.SSA.CASTimestampCollapse.Triples

/-! One-way discard on Neel Krishnaswami's physical atomic RA scheduler. -/

public section
namespace SSA.CASTimestampCollapse

open Nom RAV CASViewRefinement
variable {A : Type} [DecidableEq A] {l : A} {k : ℕ} {m n : Mem A}

/-- Removing the repeated timestamp preserves every live cell's last value. -/
theorem Memory.same_heap (p : Memory l k m n) : erase m = erase n :=
  Proofs.same_heap p

variable [Infinite A]

/-- Fresh choices of the upper run are available below even when the
histories have different lengths. -/
theorem Memory.support (p : Memory l k m n) : supp (𝔸 := A) m ⊆ supp n :=
  Proofs.memory_supp p

variable {X : Type} [Nominal A X] {c d d' : Config A X} {p : Mem A} {B : Finset A}

/-- Replay an upper step with the same private names. Only the absence of an
immediate fault below is needed. -/
theorem Shift.step (h : Shift l k c m d n) (safe : ¬ RPoolFault (Atomic.mach A) c m)
    (hs : RPoolStep (Atomic.mach A) d n B d' p) :
    ∃ c' q, RPoolStep (Atomic.mach A) c m B c' q ∧ Shift l k c' q d' p :=
  Proofs.pool_step h safe hs

/-- All interleavings are allowed once every thread above is past the repeated write. -/
theorem Shift.reaches (h : Shift l k c m d n) (safe : ¬ RPoolFaults (Atomic.mach A) c m)
    (hr : RPoolReaches (Atomic.mach A) d n d' p) :
    ∃ c' q, RPoolReaches (Atomic.mach A) c m c' q ∧ Shift l k c' q d' p :=
  Proofs.reaches h safe hr

/-- A safe lower pool can match every upper outcome, including possible deadlock. -/
theorem Shift.refines (h : Shift l k c m d n) (safe : ¬ RPoolFaults (Atomic.mach A) c m) :
    ErasedLe d n c m :=
  Proofs.refines h safe

/-- Project to the same nominal observation and fault-sensitive order as the mismatch rule. -/
theorem ErasedLe.observed_le (h : ErasedLe c m d n) : Pool.OutLe (observed c m) (observed d n) :=
  Proofs.observed_le h

variable {V W : RA.View A} {w : Val A} {h : Hist A} {r : Tree (thrSig A (Atomic.asig A)).R X}

/-- A successful same-value write makes the shift available to the singleton
continuation. The bound is local to the clock for the repeated address. -/
theorem success_shift (hc : Atomic.Chain m) (e : m.val l = some ⟨h⟩)
    (b : Bounded (Views.init V) m l h.lastTs) (hs : CASOutcomes.Step l w w V m (.inr .unit) W n) :
    Shift l h.lastTs (start r V) m (start r W) n :=
  Proofs.success_shift hc e b hs

/-- The one-way rule with a clock bound only at the addressed cell. The
prefix may have successful and mismatching branches from the same start. -/
theorem discard_at (fin : Tree.FinSupp A r) (hc : Atomic.Chain m) (e : m.val l = some ⟨h⟩)
    (seen : h.firstTs ≤ V.ts l) (b : Bounded (Views.init V) m l h.lastTs)
    (safe : ¬ RPoolFaults (Atomic.mach A) (start r V) m) :
    ErasedLe (start (discard l w w r) V) m (start r V) m :=
  Proofs.discard_at fin hc e seen b safe

/-- On initialized inputs an enabled CAS that repeats its expected value
can only restrict the erased outcomes of a safe direct continuation. -/
theorem discard_clocked (fin : Tree.FinSupp A r) (hc : Clocked (Views.init V) m)
    (e : m.val l = some ⟨h⟩) (seen : h.firstTs ≤ V.ts l)
    (safe : ¬ RPoolFaults (Atomic.mach A) (start r V) m) :
    ErasedLe (start (discard l w w r) V) m (start r V) m :=
  discard_at fin hc.chain e seen (hc.bound l h e) safe

open SepAlg
variable {g : Mem A} {U : RA.View A} {x : X}
  {P : Set (RA.View A × Mem A)} {Q : Set (X × RA.View A × Mem A)}

/-- Project a direct partial triple through the comparison. The bound exit has
a representative satisfying the post with the original frame in erased memory. -/
theorem ErasedLe.framed_exit (rel : ErasedLe c m (start r V) m)
    (ht : RPoolTripleV (Atomic.mach A) (St.init r) P Q) (hp : (V, p) ∈ P) (hj : Join p g m)
    (hx : RPoolExitsV (Atomic.mach A) c m B x U n) (F : Finset A) :
    ∃ B' y W q H, Res.mk B (x, erase n) = Res.mk B' (y, H) ∧ Disjoint B' F ∧
      Join (erase q) (erase g) H ∧ V ≤ W ∧ (y, W, q) ∈ Q :=
  Proofs.framed_exit rel ht hp hj hx F

/-- The direct total triple additionally excludes divergence and deadlock of
the prefixed program at this framed start. -/
theorem discard_total (fin : Tree.FinSupp A r) (hc : Clocked (Views.init V) m)
    (e : m.val l = some ⟨h⟩) (seen : h.firstTs ≤ V.ts l)
    (ht : RPoolTripleTotalV (Atomic.mach A) (St.init r) P Q) (hp : (V, p) ∈ P) (hj : Join p g m) :
    let c := start (discard l w w r) V
    ErasedLe c m (start r V) m ∧ ¬ RPoolDiverges (Atomic.mach A) c m ∧
      ¬ RPoolDeadlocks9BA (Atomic.mach A) c m :=
  Proofs.discard_total fin hc e seen ht hp hj

/-- Even a post that ignores the view can distinguish success if it retains raw history. -/
theorem success_changes_post (x : X) (hs : CASOutcomes.Step l w w V m (.inr .unit) U n) :
    let P := {(V, m)}
    let Q : Set (X × RA.View A × Mem A) := {z | z.2.2 = m}
    RPoolTripleTotalV (Atomic.mach A) (St.init (Tree.ret x)) P Q ∧
      ¬ RPoolTripleV (Atomic.mach A) (St.init (discard l w w (Tree.ret x))) P Q :=
  Proofs.success_changes_post x hs

end SSA.CASTimestampCollapse
