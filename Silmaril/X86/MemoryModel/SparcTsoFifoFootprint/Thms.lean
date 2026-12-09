module

public import Silmaril.X86.MemoryModel.SparcTsoFifoFootprint.Defs
public import Silmaril.X86.MemoryModel.SparcTsoFifo.Thms
import Silmaril.Proofs.X86.MemoryModel.SparcTsoFifoFootprint.Par
public import Silmaril.Semantics.SparcTso.Execution.Defs

/-!
# FIFO machine actions as §3.4 footprint steps: theorems

Single-action and single-thread slice of the correspondence between the FIFO TSO
machine and the footprints of Kavanagh–Brookes (arXiv:1711.00931v4, §3.4). Proofs are in
`Silmaril.Proofs.X86.MemoryModel.SparcTsoFifoFootprint.Action`.

* **Soundness.** Every `ThreadStep` is an `FpStep` of the encoded states
  (`fpStep_of_threadStep`), so every thread run is a run of footprint steps
  (`fpRun_of_threadRun`, `fpRun_of_tagged`). Composed with the FIFO bridge,
  linearisations of `P_T` pomsets give footprint runs (`fpRun_of_pt`).
* **Converse.** For reads, buffer writes and `δ`, a footprint step from an encoded state
  is a machine action with the encoded result (`threadStep_of_fpStep`). For global
  writes it is not (`write_fpStep_not_threadStep`): the encoding keeps, per location,
  the newest buffered value and the count, not the FIFO order across locations, so
  only the pomset order can say that `(x, v)` is the oldest entry.

* **Executions, chain slice.** A run of footprint steps is one footstep of
  `chainFp` (`chain_of_fpRun`), so by `Exec.of_chain` a single-thread
  machine run, from and to an empty buffer, of a chain pomset's events in order is an
  execution `(encodeOn D m [], encodeOn D m' []) ∈ Exec P`, for any finite `D` containing
  the locations of `P` (`mem_exec_of_threadRun`). From the denotation
  (`mem_exec_of_ptso`): a *linear* `P_TSO` pomset of a command without `∥`, with a
  nonempty linearisation `Λ`, executes from memory `m` to `applyWrites m Λ` under the
  explicit shared-read hypothesis `ReadsShared`. The FIFO discipline is derived
  (`Cmd.pt_bufSound`), not assumed. Checked instance: `x := 1` (`store_mem_exec`).

* **Executions, top-level `∥`.** A two-thread machine run of an event order of
  `P₁ ∥ P₂` (linear, nonempty components), with `P₁` on `t₁` and `P₂` on `t₂ ≠ t₁` and both
  buffers empty at the start and at the end, is an execution of `P₁ ∥ P₂`
  (`mem_exec_par_of_run`). Each thread's view is a footstep of its component under the
  `Par` projection (`Slot.parLeftProj`/`parRightProj`): the other thread's global writes
  are foreign writes on the shared memory, its other actions change nothing the thread
  sees. Prop. 3.8 (`pomsetFp_par_par`) combines the two, and its side conditions are
  proved, not assumed: `ζ` of the four states from the empty buffers, `σ₁ ⇑ σ₂` because
  both requirements lie in the common initial state, `τ₁ ⇑ τ₂` because both effects lie in
  the common final state. Checked instance: a read of `x = 0` between a buffered `x := 1`
  and its flush (`Examples.par_mem_exec`).

Assumptions and limits, stated in the hypotheses: one thread; empty buffers at both ends
(as `Exec` requires; for `∥`, the threads' buffers at fork and join); linear pomsets
only, per component for `∥` (expressions with binary operators fork, so their
pomsets are not chains); `ReadsShared` for reads that find nothing buffered. No converse
from `Exec(P)` to machine runs is claimed: by `write_fpStep_not_threadStep` the compressed
buffer state cannot justify one step by step.
-/

public section

namespace Silmaril.X86.MemoryModel.SparcTsoFifo

open Silmaril.Semantics Silmaril.Semantics.SparcTso BState
open Silmaril.X86.MemoryModel.Tso (State Execution)

universe u

variable {Loc Val : Type u} [DecidableEq Loc]

/-- Every machine action of one thread is a footprint step of the encoded states. -/
theorem fpStep_of_threadStep {σ σ' : (Loc → Val) × Buf Loc Val} {a : Act Loc Val}
    (h : ThreadStep σ a σ') : FpStep (encode σ.1 σ.2) a (encode σ'.1 σ'.2) :=
  Proofs.X86.MemoryModel.SparcTsoFifoFootprint.fpStep_of_threadStep h

theorem fpRun_of_threadRun {σ σ' : (Loc → Val) × Buf Loc Val} {Λ : List (Act Loc Val)}
    (h : Execution ThreadStep σ Λ σ') : Execution FpStep (encode σ.1 σ.2) Λ (encode σ'.1 σ'.2) :=
  Proofs.X86.MemoryModel.SparcTsoFifoFootprint.fpRun_of_threadRun h

theorem fpRun_of_tagged {Tid : Type u} [DecidableEq Tid] {s s' : State Tid Loc Val} {t : Tid}
    {Λ : List (Act Loc Val)} (h : Execution TStep s (tag t Λ) s') :
    Execution FpStep (encode s.memory (s.buffer t)) Λ (encode s'.memory (s'.buffer t)) :=
  Proofs.X86.MemoryModel.SparcTsoFifoFootprint.fpRun_of_tagged h

/-- Denotation, machine and footprints: a linearisation of a `P_T` pomset of a command
without `∥` whose unbuffered reads see memory is a run of footprint steps. -/
theorem fpRun_of_pt {Tid : Type u} [DecidableEq Tid] {c : Cmd Loc Val} (hc : SingleThread c)
    {L L' : Buf Loc Val} {P : TPomset Loc Val} (hP : (P, L') ∈ c.pt L)
    {Λ : List (Act Loc Val)} (hΛ : P.IsLinearization Λ) {s : State Tid Loc Val} {t : Tid}
    (hs : s.buffer t = L) (hr : ReadsShared s (tag t Λ)) :
    Execution FpStep (encode s.memory L) Λ (encode (applyWrites s.memory Λ) L') :=
  Proofs.X86.MemoryModel.SparcTsoFifoFootprint.fpRun_of_pt hc hP hΛ hs hr

/-- Reads, buffer writes and `δ`: a footprint step from an encoded state is a machine
action with the encoded result. -/
theorem threadStep_of_fpStep {m : Loc → Val} {L : Buf Loc Val} {a : Act Loc Val}
    {σ' : BState Loc Val} (ha : ∀ x v, a ≠ .write x v) (h : FpStep (encode m L) a σ') :
    ∃ m' L', ThreadStep (m, L) a (m', L') ∧ σ' = encode m' L' :=
  Proofs.X86.MemoryModel.SparcTsoFifoFootprint.threadStep_of_fpStep ha h

/-- Global writes have no converse: the footprint of `x := 2` applies with `y := 1`
buffered before it, where the machine can only flush `y := 1`. -/
theorem write_fpStep_not_threadStep :
    FpStep (encode (fun _ => 0) ([(true, 1), (false, 2)] : Buf Bool ℕ)) (.write false 2)
        (upd (encode (fun _ => 0) [(true, 1), (false, 2)])
          (union (gl false 2) (bf false (BEntry.mk 2 0)))) ∧
      ¬ ∃ m' L', ThreadStep ((fun _ => 0), ([(true, 1), (false, 2)] : Buf Bool ℕ))
        (.write false 2) (m', L') :=
  Proofs.X86.MemoryModel.SparcTsoFifoFootprint.write_fpStep_not_threadStep

/-- A run of footprint steps is one footstep of the chain footprint of its actions. -/
theorem chain_of_fpRun {σ σ' : BState Loc Val} {Λ : List (Act Loc Val)}
    (h : Execution FpStep σ Λ σ') :
    ∃ s ∈ chainFp (Λ.map (·, [])), BState.Sub s.1 σ ∧ σ' = upd σ s.2 :=
  Proofs.X86.MemoryModel.SparcTsoFifoFootprint.chain_of_fpRun h

/-- A single-thread machine run, from and to an empty buffer, of a chain pomset's events
in order is an execution, on any finite set of locations containing those of `P`. -/
theorem mem_exec_of_threadRun {P : TPomset Loc Val} (es : List P.E) (hne : es ≠ [])
    (hpw : es.Pairwise P.lt) (hall : ∀ e, e ∈ es) {m m' : Loc → Val}
    (h : Execution ThreadStep (m, []) (es.map P.label) (m', [])) (D : Finset Loc)
    (hD : ∀ e x, (P.label e).loc = some x → x ∈ D) :
    (encodeOn D m [], encodeOn D m' []) ∈ Exec P :=
  Proofs.X86.MemoryModel.SparcTsoFifoFootprint.mem_exec_of_threadRun es hne hpw hall h D hD

/-- From the denotation to `Exec(P)`, for linear `P_TSO` pomsets of commands without `∥`,
under the shared-read hypothesis. -/
theorem mem_exec_of_ptso {c : Cmd Loc Val} (hc : SingleThread c) {P : TPomset Loc Val}
    (hP : P ∈ c.ptso) (hlin : P.IsLinear) {Λ : List (Act Loc Val)} (hΛ : P.IsLinearization Λ)
    (hne : Λ ≠ []) (m : Loc → Val)
    (hr : ReadsShared (⟨m, fun _ => []⟩ : State PUnit.{u + 1} Loc Val) (tag PUnit.unit Λ))
    (D : Finset Loc) (hD : ∀ e x, (P.label e).loc = some x → x ∈ D) :
    (encodeOn D m [], encodeOn D (applyWrites m Λ) []) ∈ Exec P :=
  Proofs.X86.MemoryModel.SparcTsoFifoFootprint.mem_exec_of_ptso hc hP hlin hΛ hne m hr D hD

/-- `δ → x̄:=1 → x:=1`, the `P_TSO` pomset of `x := 1`, executes from `x = 0` to `x = 1`. -/
theorem Examples.store_mem_exec :
    (encodeOn Finset.univ (fun _ => 0) [],
      encodeOn Finset.univ (Function.update (fun _ => (0 : ℤ)) false 1) []) ∈
      Exec Examples.storePomset :=
  Proofs.X86.MemoryModel.SparcTsoFifoFootprint.store_mem_exec

/-- **Two-thread runs are executions of `P₁ ∥ P₂`.** `τ` lists the events of `P₁ ∥ P₂`
once and never before a predecessor; `P₁`, `P₂` are linear and nonempty; the machine runs
`τ` with `P₁` on `t₁` and `P₂` on `t₂ ≠ t₁`, both buffers empty before and after. -/
theorem mem_exec_par_of_run {Tid : Type u} {P₁ P₂ : TPomset Loc Val} [Nonempty P₁.E]
    [Nonempty P₂.E] (h₁ : P₁.IsLinear) (h₂ : P₂.IsLinear) (τ : List (P₁.E ⊕ P₂.E))
    (hnd : τ.Nodup) (hall : ∀ e, e ∈ τ)
    (hpw : τ.Pairwise fun a b => ¬ (Pomset.par P₁ P₂).lt b a) {t₁ t₂ : Tid} (hne : t₁ ≠ t₂)
    {s s' : State Tid Loc Val} (hs₁ : s.buffer t₁ = []) (hs₂ : s.buffer t₂ = [])
    (hs₁' : s'.buffer t₁ = []) (hs₂' : s'.buffer t₂ = [])
    (h : Execution TStep s (tagEvents t₁ t₂ τ) s') (D : Finset Loc)
    (hD : ∀ e x, ((Pomset.par P₁ P₂).label e).loc = some x → x ∈ D) :
    (encodeOn D s.memory [], encodeOn D s'.memory []) ∈ Exec (Pomset.par P₁ P₂) :=
  Proofs.X86.MemoryModel.SparcTsoFifoFootprint.mem_exec_par_of_run h₁ h₂ τ hnd hall hpw hne
    hs₁ hs₂ hs₁' hs₂' h D hD

/-- `(x̄:=1 → x:=1) ∥ (x=0)`, run as `x̄:=1`, `x=0`, `x:=1` on two threads, executes from
`x = 0` to `x = 1`: the read sees memory while the store is still buffered. -/
theorem Examples.par_mem_exec :
    (encodeOn Finset.univ (fun _ => 0) [],
      encodeOn Finset.univ (Function.update (fun _ => (0 : ℕ)) false 1) []) ∈
      Exec (Pomset.par (Pomset.ofList [.bufWrite false 1, .write false 1])
        (Pomset.ofList [.read false 0])) :=
  Proofs.X86.MemoryModel.SparcTsoFifoFootprint.ParExample.mem_exec

end Silmaril.X86.MemoryModel.SparcTsoFifo
