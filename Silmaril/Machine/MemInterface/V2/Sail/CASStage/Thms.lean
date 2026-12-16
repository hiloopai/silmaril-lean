module

public import Silmaril.Machine.MemInterface.V2.Sail.CASStage.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.CASStage.Steps

/-! Comparison at the level of returned and stored words. Views in the two
machines need not agree. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.CASStage

open Futex (Word)
open Silmaril.X86.MemoryModel.Tso (Mem XState)
open _root_.SSA.RAV (Hist)

variable {A : Type}

theorem encode_injective : Function.Injective (encode (A := A)) := Proofs.encode_injective

variable [DecidableEq A] [Infinite A] {l : A} {c : AtomicWord.Cmd} {old : Word}
    {b b' : Mem} {V U : SSA.RA.View A} {m m' : SSA.RAV.Mem A} {h : Hist A}

/-- Lift one Sail linearization point. The original first timestamp remains
valid for other observers, and the calling thread's nominal view grows. -/
theorem lift_update (same : Agrees c.addr l b m h) (seen : h.firstTs ≤ V.ts l)
    (up : AtomicWord.Update b c old b') :
    ∃ U m' h', Step l c old V m U m' ∧ Agrees c.addr l b' m' h' ∧
      h'.firstTs = h.firstTs ∧ V ≤ U ∧ LatestViews l c old V U h h' :=
  Proofs.lift_update same seen up

/-- Every writing outcome agrees with the shared word. For a mismatch
it suffices that the nominal observer has already seen the last timestamp. -/
theorem read_of_step (same : Agrees c.addr l b m h) (step : Step l c old V m U m')
    (latest : c.succeeds old = true ∨ h.lastTs ≤ V.ts l) :
    Futex.readWord b c.addr = some old :=
  Proofs.read_of_step same step latest

variable {T : Type} {t : T} {e : AtomicWord.Event T}

theorem lift_sc (same : Agrees c.addr l b m h) (seen : h.firstTs ≤ V.ts l)
    (sail : AtomicWord.sc t c old e b b') :
    ∃ U m' h', Step l c old V m U m' ∧ Agrees c.addr l b' m' h' ∧
      h'.firstTs = h.firstTs ∧ V ≤ U ∧ LatestViews l c old V U h h' :=
  lift_update same seen (AtomicWord.sc_iff.mp sail).2

variable [DecidableEq T]

theorem lift_tso {s s' : XState T} (same : Agrees c.addr l s.memory m h)
    (seen : h.firstTs ≤ V.ts l) (sail : AtomicWord.tso t c old e s s') :
    ∃ U m' h', Step l c old V m U m' ∧ Agrees c.addr l s'.memory m' h' ∧
      h'.firstTs = h.firstTs ∧ V ≤ U ∧ LatestViews l c old V U h h' :=
  lift_update same seen (AtomicWord.tso_iff.mp sail).2.2.1

theorem lift_ra {s s' : RA.State T} (same : Agrees c.addr l (RA.finalMem s) m h)
    (seen : h.firstTs ≤ V.ts l) (sail : AtomicWord.ra t c old e s s') :
    ∃ U m' h', Step l c old V m U m' ∧ Agrees c.addr l (RA.finalMem s') m' h' ∧
      h'.firstTs = h.firstTs ∧ V ≤ U ∧ LatestViews l c old V U h h' :=
  lift_update same seen (AtomicWord.ra_update sail)

omit [DecidableEq A] [Infinite A] in
/-- A ready RA word can return exactly the latest bits, even if the
corresponding nominal observer is behind. -/
theorem ra_reply_iff {s : RA.State T} (ready : AtomicWord.Ready c.addr s)
    (same : Agrees c.addr l (RA.finalMem s) m h) :
    (∃ s', AtomicWord.ra t c old ⟨t, c, old⟩ s s' ∧ AtomicWord.Ready c.addr s') ↔
      h.lastVal = encode old :=
  Proofs.ra_reply_iff ready same

omit [Infinite A] in
/-- Exact visibility boundary for a disjoint payload. If Sail acquires,
the writer must have no new payload timestamp to publish. Otherwise
the predecessor must have no new timestamp for the reader to acquire. -/
theorem payload_iff {s s' : RA.State T} {h' : Hist A} {x : Nat} {y : A}
    (sail : AtomicWord.ra t c old e s s') (src : LatestViews l c old V U h h')
    (hx : ¬ RA.InSpan c.addr.val 4 x) (hy : y ≠ l)
    (hv : V.ts y = s.view t x) (hp : h.lastVw.ts y = AtomicWord.prior s c.addr x) :
    (U.ts y = s'.view t x ∧ h'.lastVw.ts y = AtomicWord.prior s' c.addr x) ↔
      (if c.acquires old then V.ts y ≤ h.lastVw.ts y else h.lastVw.ts y ≤ V.ts y) :=
  Proofs.payload_iff sail src hx hy hv hp

end Silmaril.Machine.MemInterface.V2.Sail.CASStage
