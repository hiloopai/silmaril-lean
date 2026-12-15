module

public import Silmaril.Machine.MemInterface.V2.Sail.RA.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RA.Control
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RA.Inclusion
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RA.Provenance
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RA.Simulation
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RA.Laws

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RA

open V2.X86 Silmaril.X86.MemoryModel.Tso

variable {T Q : Type}

@[simp] theorem finalMem_initial (m : Mem) : finalMem (initial (T := T) m) = m := rfl

theorem entry_none (a : Nat) (bs : List Byte) (x : Nat) :
    entryByte a bs x = none ↔ ¬ InSpan a bs.length x :=
  Proofs.entry_none a bs x

theorem read_congr {m u : Mem} {a n : Nat} (h : ∀ x, InSpan a n x → m x = u x) :
    readMem m a n = readMem u a n :=
  Proofs.read_congr h

theorem advance_mono (v : View) (a : Nat) (bs : List Byte) (k x : Nat) :
    v x ≤ advance v a bs k x :=
  Proofs.advance_mono v a bs k x

theorem acquire_mono (s : State T) (src v : View) (a n x : Nat) :
    v x ≤ acquire s src v a n x :=
  Proofs.acquire_mono s src v a n x

/-- All bytes of the imported release view are lower bounds, even outside the read. -/
theorem acquire_source (s : State T) (src v : View) {a n y : Nat}
    (hy : InSpan a n y) (x : Nat) :
    released s (src y) x ≤ acquire s src v a n x :=
  Proofs.acquire_source s src v hy x

theorem acquire_le (s : State T) (src v : View) (a n x b : Nat)
    (hv : v x ≤ b) (hs : ∀ y, InSpan a n y → released s (src y) x ≤ b) :
    acquire s src v a n x ≤ b :=
  Proofs.acquire_le s src v a n x b hv hs

variable [DecidableEq T] {s s' : State T} {t : T} {e : XEvent T}
    {a : Nat} {bs : List Byte}

/-- An acquire carries every source's past into the issuing thread. -/
theorem load_sources (h : Step s (.load t a bs) s') :
    ∃ src, s' = load s t a bs src ∧ readMem (atView s src) a bs.length = some bs ∧
      ∀ y, InSpan a bs.length y →
        s.view t y ≤ src y ∧ src y ≤ s.latest y ∧ s'.view t y = src y ∧
        ∀ x, released s (src y) x ≤ s'.view t x :=
  Proofs.load_sources h

/-- A thread's byte views never decrease. -/
theorem view_mono (h : Step s e s') (u : T) (x : Nat) : s.view u x ≤ s'.view u x :=
  Proofs.view_mono h u x

theorem latest_mono (h : Step s e s') (x : Nat) : s.latest x ≤ s'.latest x :=
  Proofs.latest_mono h x

/-- The current-byte test suffices for replaying a read on a single heap. -/
theorem load_latest (h : Step s (.load t a bs) s')
    (seen : ∀ x, InSpan a bs.length x → s.latest x ≤ s.view t x) :
    readMem (finalMem s) a bs.length = some bs :=
  Proofs.load_latest h seen

theorem load_frame (h : Step s (.load t a bs) s') :
    s'.latest = s.latest ∧ finalMem s' = finalMem s :=
  Proofs.load_frame h

theorem fence_frame (h : Step s (.fence t) s') :
    s'.latest = s.latest ∧ finalMem s' = finalMem s :=
  Proofs.fence_frame h

/-- Both the stamp and the data of an untouched byte are preserved. -/
theorem store_frame (h : Step s (.store t a bs) s') {x : Nat} (hx : ¬ InSpan a bs.length x) :
    s'.latest x = s.latest x ∧ finalMem s' x = finalMem s x :=
  Proofs.store_frame h hx

/-- If the writer knows the latest bytes, its store becomes latest on the whole span. -/
theorem store_latest (h : Step s (.store t a bs) s')
    (seen : ∀ x, InSpan a bs.length x → s.latest x ≤ s.view t x) :
    finalMem s' = writeMem (finalMem s) a bs ∧
      ∀ x, InSpan a bs.length x → s'.latest x ≤ s'.view t x :=
  Proofs.store_latest h seen

/-- Removing provenance yields exactly the instruction word, including repetitions. -/
theorem trace_events {es : List (XEvent T)} (h : Execution Step s es s') :
    s'.trace.map Record.event = s.trace.map Record.event ++ es :=
  Proofs.trace_events h

theorem factors (P : Control.Program x86Interface T Q) :
    Control.Factors (P.run handler noEnv) P.schedule (Control.memory Step noEnv) :=
  Proofs.factors P

/-- Factor a visible run with both RA states fixed. -/
theorem visible_iff (P : Control.Program x86Interface T Q) (q q' : Q)
    (s s' : State T) (es : List (XEvent T)) :
    Visible.Runs (P.run handler noEnv) (q, s) es (q', s') ↔
      Visible.Runs P.schedule q es q' ∧ Execution Step s es s' :=
  Proofs.visible_iff P q q' s s' es

/-- Characterize the common observation by an independent control and memory execution. -/
theorem runs_iff (P : Control.Program x86Interface T Q) (q q' : Q)
    (m : Mem) (es : List (XEvent T)) (u : Mem) :
    Runs P q q' m es u ↔ Visible.Runs P.schedule q es q' ∧
      ∃ s, Execution Step (initial m) es s ∧ finalMem s = u :=
  Proofs.runs_iff P q q' m es u

variable {P : Control.Program x86Interface T Q}
    {q q' : Q} {es : List (XEvent T)} {m u : Mem} {v : XState T}

/-- Modification stamps distinguish store occurrences even when the data agree. -/
theorem unique_stores (h : Execution Step (initial m) es s) :
    (s.trace.filterMap Record.writeStamp).Nodup := Proofs.unique_stores h

/-- Every byte in the reply comes from initialization or a store in the
strict prefix. The recorded source timestamp identifies that store. -/
theorem load_origin (h : Execution Step (initial m) es s)
    (st : Step s (.load t a bs) s') :
    ∃ src, s' = load s t a bs src ∧ ∀ x, InSpan a bs.length x →
      (src x = 0 ∧ m x = entryByte a bs x) ∨
      (0 < src x ∧ ∃ j b vs, ⟨.store j b vs, fun _ => src x⟩ ∈ s.trace ∧
        InSpan b vs.length x ∧ entryByte b vs x = entryByte a bs x) :=
  Proofs.load_origin h st

/-- The byte-machine theorem also applies beyond Sail's 64-bit base addresses. -/
theorem tso_execution (h : Execution XWeakStep (xembed m) es v) (empty : ∀ t, v.buffer t = [])
    (ordinary : ∀ t a xs ys, .rmw t a xs ys ∉ es) :
    ∃ s, Execution Step (initial m) es s ∧ finalMem s = v.memory :=
  Proofs.tso_execution h empty ordinary

/-- Both control endpoints, the entire visible instruction word and
the drained partial byte memory are preserved. -/
theorem of_tso (h : Visible.Runs (P.run Control.tso XFlush) (q, xembed m) es (q', v))
    (empty : ∀ t, v.buffer t = []) : Runs P q q' m es v.memory :=
  Proofs.of_tso h empty

/-- Composition with the existing Sail SC-to-TSO embedding. -/
theorem of_sc (h : Visible.Runs (P.run Control.sc Control.noEnv) (q, m) es (q', u)) :
    Runs P q q' m es u :=
  Proofs.of_sc h

/-- For any finite prefix the word and residual control are preserved.
The endpoint memory agrees after some finite additional propagation. -/
theorem of_tso_prefix (h : Visible.Runs (P.run Control.tso XFlush) (q, xembed m) es (q', v)) :
    ∃ w, XFlushes v w ∧ (∀ t, w.buffer t = []) ∧ Runs P q q' m es w.memory :=
  Proofs.of_tso_prefix h

end Silmaril.Machine.MemInterface.V2.Sail.RA
