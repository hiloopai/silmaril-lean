module

public import Silmaril.X86.MemoryModel.SparcTsoFifo.Defs
public import Silmaril.Semantics.SparcTso.Buffered.Thms
import Silmaril.Proofs.X86.MemoryModel.SparcTsoFifo.Examples
import Silmaril.Proofs.X86.MemoryModel.SparcTsoFifo.Par

/-!
# SPARC TSO buffered pomsets and the FIFO store-buffer machine: theorems

Kavanagh–Brookes ([arXiv:1711.00931v4](https://arxiv.org/abs/1711.00931v4)) §3.3
against the word-granular FIFO TSO machine `Silmaril.X86.MemoryModel.Tso`. Proofs are in
`Silmaril.Proofs.X86.MemoryModel.SparcTsoFifo`.

* **Actions are machine transitions.** `x̄ := v` is the machine's `store` step, `x = v`
  its `load` step, `x := v` a `Flush` of the thread's oldest entry, `δ` nothing; every
  `Flush` is a global write of some thread (`tstep_*_iff`, `flush_iff`).
* **Runs.** A tagged trace runs on the machine exactly when each thread's projection is
  a run of its own FIFO buffer, every read that finds nothing buffered returns the
  shared memory, and the final memory applies the global writes in order (`exec_iff`).
  Tagged runs project to `WeakStep` runs on their observable events, followed by the
  trailing flushes (`weak_of_tagged`), and fence-free `WeakStep` runs lift back
  (`tagged_of_weak`). Two-thread runs are `Concurrent` outcomes (`concurrent_of_tagged`).
* **FIFO.** In a buffer run, the start buffer followed by the buffered writes is the
  flushed writes followed by the final buffer (`bufRun_fifo`).
* **Denotations.** For a command without `∥`, every linearisation of every pomset of
  `P_T_L(c)` with result buffer `L'` is a buffer run from `L` to `L'`
  (`Cmd.pt_bufSound`), and the same holds for expressions (`VExp.pt_bufSound`,
  `BExp.ptAt_bufSound`), including the fork/join of binary operators. Infinite loop
  unrollings have no linearisation (`unrollOmegaTso_not_lin`).
* **Executions.** Such a linearisation runs on the machine from any state whose thread
  buffer is `L`, ending with buffer `L'` and the memory `applyWrites`, exactly when its
  reads that find nothing buffered see memory (`exec_of_pt`, `exists_exec_of_pt_iff`).
  `P_TSO` linearisations flush every buffered write, in order (`ptso_fifo`).
* **Fork/join.** The `∥` clause flushes the parent buffer and runs both sides from and to
  empty buffers. Every linearisation of a pomset of `P_T_L(c₁ ∥ c₂)` is the flush of `L`
  followed by an interleaving of linearisations of the two sides (`par_pt_lin`, from
  `IsLinearization.split_par`), and every such interleaving arises (`par_pt_of_interleave`). With the parent on thread `t` and the sides on fresh
  threads `t₁ ≠ t₂` with empty buffers, it runs under `ReadsShared` and ends with all three
  buffers empty (`exec_par_pt`; `exec_forkJoin` is the same run from the clause's parts).
  `∥` below the top level of a command is not covered.

Not covered: fences (the §3.5 extension `FCmd`), locked read-modify-writes and
byte-granular accesses (`XState`), and infinite executions. The converse direction from
machine runs to pomsets of a given command needs an operational reading of `Cmd`, which
the repository does not have; for single-thread traces, `exec_tag_iff` gives the buffer
run and read conditions that such a converse would have to produce.
-/

public section

namespace Silmaril.X86.MemoryModel.SparcTsoFifo

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset
open Silmaril.X86.MemoryModel.Tso (State Event Execution Step Flush WeakStep Concurrent)
open Silmaril.Memory (shuffles)

universe u

variable {Tid Loc Val : Type u}

/-! ## One buffer -/

section Buffer

variable [DecidableEq Loc]

/-- The FIFO discipline of a buffer run. -/
theorem bufRun_fifo {L L' : Buf Loc Val} {Λ : List (Act Loc Val)} (h : BufRun L Λ L') :
    L ++ bufferedWrites Λ = globalWrites Λ ++ L' :=
  Proofs.X86.MemoryModel.SparcTsoFifo.bufRun_fifo h

theorem bufRun_deterministic {L L₁ L₂ : Buf Loc Val} {Λ : List (Act Loc Val)}
    (h₁ : BufRun L Λ L₁) (h₂ : BufRun L Λ L₂) : L₁ = L₂ :=
  Proofs.X86.MemoryModel.SparcTsoFifo.bufRun_deterministic h₁ h₂

end Buffer

/-! ## Actions on the machine -/

section Machine

variable [DecidableEq Tid] [DecidableEq Loc]

/-- `x = v` of thread `t` is the machine's load. -/
theorem tstep_read_iff {s s' : State Tid Loc Val} {t : Tid} {x : Loc} {v : Val} :
    TStep s (t, .read x v) s' ↔ Step s (.load t x v) s' :=
  Proofs.X86.MemoryModel.SparcTsoFifo.tstep_read_iff

/-- `x̄ := v` of thread `t` is the machine's store. -/
theorem tstep_bufWrite_iff {s s' : State Tid Loc Val} {t : Tid} {x : Loc} {v : Val} :
    TStep s (t, .bufWrite x v) s' ↔ Step s (.store t x v) s' :=
  Proofs.X86.MemoryModel.SparcTsoFifo.tstep_bufWrite_iff

/-- `x := v` of thread `t` flushes `t`'s oldest entry, which must be `(x, v)`. -/
theorem tstep_write_iff {s s' : State Tid Loc Val} {t : Tid} {x : Loc} {v : Val} :
    TStep s (t, .write x v) s' ↔ ∃ rest, s.buffer t = (x, v) :: rest ∧
      s' = ⟨Function.update s.memory x v, Function.update s.buffer t rest⟩ :=
  Proofs.X86.MemoryModel.SparcTsoFifo.tstep_write_iff

/-- `δ` is no transition. -/
theorem tstep_skip_iff {s s' : State Tid Loc Val} {t : Tid} :
    TStep s (t, .skip) s' ↔ s' = s := Proofs.X86.MemoryModel.SparcTsoFifo.tstep_skip_iff

/-- Every machine flush is a global write of some thread, and conversely. -/
theorem flush_iff {s s' : State Tid Loc Val} :
    Flush s s' ↔ ∃ t x v, TStep s (t, .write x v) s' :=
  Proofs.X86.MemoryModel.SparcTsoFifo.flush_iff

/-- Machine runs of tagged traces: per-thread buffer runs, shared reads, and the memory
after the global writes. -/
theorem exec_iff {s s' : State Tid Loc Val} {tr : List (Tid × Act Loc Val)} :
    Execution TStep s tr s' ↔ (∀ t, BufRun (s.buffer t) (proj t tr) (s'.buffer t)) ∧
      ReadsShared s tr ∧ s'.memory = applyWrites s.memory (tr.map Prod.snd) :=
  Proofs.X86.MemoryModel.SparcTsoFifo.exec_iff

/-- One thread's run on the machine. -/
theorem exec_tag_iff {s s' : State Tid Loc Val} {t : Tid} {Λ : List (Act Loc Val)} :
    Execution TStep s (tag t Λ) s' ↔ BufRun (s.buffer t) Λ (s'.buffer t) ∧
      (∀ t', t' ≠ t → s'.buffer t' = s.buffer t') ∧ ReadsShared s (tag t Λ) ∧
      s'.memory = applyWrites s.memory Λ := Proofs.X86.MemoryModel.SparcTsoFifo.exec_tag_iff

/-- Projection: a tagged run is a `WeakStep` run of its observable events, then flushes. -/
theorem weak_of_tagged {s s' : State Tid Loc Val} {tr : List (Tid × Act Loc Val)}
    (h : Execution TStep s tr s') :
    ∃ s'', Execution WeakStep s (observe tr) s'' ∧ Silmaril.Memory.TSO.Flushes s'' s' :=
  Proofs.X86.MemoryModel.SparcTsoFifo.weak_of_tagged h

/-- Lifting: a fence-free `WeakStep` run is a tagged run with the same events. -/
theorem tagged_of_weak {s s' : State Tid Loc Val} {es : List (Event Tid Loc Val)}
    (h : Execution WeakStep s es s') (hf : ∀ t, Silmaril.Memory.Event.fence t ∉ es) :
    ∃ tr, Execution TStep s tr s' ∧ observe tr = es :=
  Proofs.X86.MemoryModel.SparcTsoFifo.tagged_of_weak h hf

/-- A run of two threads' actions is a `Concurrent` outcome of the machine. -/
theorem concurrent_of_tagged {t₁ t₂ : Tid} (hne : t₁ ≠ t₂) {s s' : State Tid Loc Val}
    {tr : List (Tid × Act Loc Val)} (h : Execution TStep s tr s')
    (ht : ∀ p ∈ tr, p.1 = t₁ ∨ p.1 = t₂) :
    Concurrent WeakStep s (observe (tag t₁ (proj t₁ tr))) (observe (tag t₂ (proj t₂ tr))) :=
  Proofs.X86.MemoryModel.SparcTsoFifo.concurrent_of_tagged hne h ht

end Machine

/-! ## Buffered denotations -/

section Denotation

variable [DecidableEq Loc]

/-- Linearisations of `P_T` of a command without `∥` are buffer runs. -/
theorem Cmd.pt_bufSound (c : Cmd Loc Val) (hc : SingleThread c) : BufSound c.pt :=
  Proofs.X86.MemoryModel.SparcTsoFifo.cmd_pt_sound c hc

/-- Linearisations of `P_T` of an integer expression are buffer runs. -/
theorem VExp.pt_bufSound (e : VExp Loc Val) : BufSoundE e.pt :=
  Proofs.X86.MemoryModel.SparcTsoFifo.vexp_pt_sound e

/-- Linearisations of `P_T_{L,t}` of a boolean expression are buffer runs. -/
theorem BExp.ptAt_bufSound (b : BExp Loc Val) (t : Bool) : BufSound (b.ptAt t) :=
  Proofs.X86.MemoryModel.SparcTsoFifo.bexp_ptAt_sound b t

/-- The infinite unrolling `I^ω` has no linearisation. -/
theorem unrollOmegaTso_not_lin (b : BExp Loc Val)
    (C : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)) {L L' : Buf Loc Val}
    {P : TPomset Loc Val} (h : (P, L') ∈ unrollOmegaTso b C L) (Λ : List (Act Loc Val)) :
    ¬ P.IsLinearization Λ := Proofs.X86.MemoryModel.SparcTsoFifo.unrollOmegaTso_not_lin b C h Λ

/-- Linearisations of `P_TSO` flush every buffered write, in order. -/
theorem ptso_fifo {c : Cmd Loc Val} (hc : SingleThread c) {P : TPomset Loc Val}
    (hP : P ∈ c.ptso) {Λ : List (Act Loc Val)} (hΛ : P.IsLinearization Λ) :
    BufRun [] Λ [] ∧ bufferedWrites Λ = globalWrites Λ :=
  Proofs.X86.MemoryModel.SparcTsoFifo.ptso_fifo hc hP hΛ

variable [DecidableEq Tid]

/-- **Single-thread execution.** A linearisation of a `P_T` pomset runs on thread `t` of
the machine from a state whose `t` buffer is `L`, ending with buffer `L'` and memory
`applyWrites`, when its reads that find nothing buffered see memory. -/
theorem exec_of_pt {c : Cmd Loc Val} (hc : SingleThread c) {L L' : Buf Loc Val}
    {P : TPomset Loc Val} (hP : (P, L') ∈ c.pt L) {Λ : List (Act Loc Val)}
    (hΛ : P.IsLinearization Λ) {s : State Tid Loc Val} {t : Tid} (hs : s.buffer t = L)
    (hr : ReadsShared s (tag t Λ)) :
    Execution TStep s (tag t Λ) ⟨applyWrites s.memory Λ, Function.update s.buffer t L'⟩ :=
  Proofs.X86.MemoryModel.SparcTsoFifo.exec_of_pt hc hP hΛ hs hr

/-- The shared-read condition is the only obstruction. -/
theorem exists_exec_of_pt_iff {c : Cmd Loc Val} (hc : SingleThread c) {L L' : Buf Loc Val}
    {P : TPomset Loc Val} (hP : (P, L') ∈ c.pt L) {Λ : List (Act Loc Val)}
    (hΛ : P.IsLinearization Λ) {s : State Tid Loc Val} {t : Tid} (hs : s.buffer t = L) :
    (∃ s', Execution TStep s (tag t Λ) s') ↔ ReadsShared s (tag t Λ) :=
  Proofs.X86.MemoryModel.SparcTsoFifo.exists_exec_of_pt_iff hc hP hΛ hs

/-- The same execution as `WeakStep`s of the observable events, then flushes. -/
theorem weak_of_pt {c : Cmd Loc Val} (hc : SingleThread c) {L L' : Buf Loc Val}
    {P : TPomset Loc Val} (hP : (P, L') ∈ c.pt L) {Λ : List (Act Loc Val)}
    (hΛ : P.IsLinearization Λ) {s : State Tid Loc Val} {t : Tid} (hs : s.buffer t = L)
    (hr : ReadsShared s (tag t Λ)) :
    ∃ s'', Execution WeakStep s (observe (tag t Λ)) s'' ∧
      Silmaril.Memory.TSO.Flushes s'' ⟨applyWrites s.memory Λ, Function.update s.buffer t L'⟩ :=
  Proofs.X86.MemoryModel.SparcTsoFifo.weak_of_pt hc hP hΛ hs hr

/-- **Fork/join.** The parent flushes its buffer; the two sides, linearised and
interleaved on fresh threads with empty buffers, run and join with all buffers empty. -/
theorem exec_forkJoin {c₁ c₂ : Cmd Loc Val} (h₁ : SingleThread c₁) (h₂ : SingleThread c₂)
    {P₁ P₂ : TPomset Loc Val} (hP₁ : (P₁, []) ∈ c₁.pt []) (hP₂ : (P₂, []) ∈ c₂.pt [])
    {Λ₁ Λ₂ : List (Act Loc Val)} (hΛ₁ : P₁.IsLinearization Λ₁) (hΛ₂ : P₂.IsLinearization Λ₂)
    {t t₁ t₂ : Tid} (h₁₀ : t₁ ≠ t) (h₂₀ : t₂ ≠ t) (h₁₂ : t₁ ≠ t₂) {s : State Tid Loc Val}
    (hs₁ : s.buffer t₁ = []) (hs₂ : s.buffer t₂ = []) {tr : List (Tid × Act Loc Val)}
    (htr : tr ∈ shuffles (tag t₁ Λ₁) (tag t₂ Λ₂))
    (hr : ReadsShared s (tag t (flushActs (s.buffer t)) ++ tr)) :
    Execution TStep s (tag t (flushActs (s.buffer t)) ++ tr)
      ⟨applyWrites s.memory (flushActs (s.buffer t) ++ tr.map Prod.snd),
        Function.update s.buffer t []⟩ :=
  Proofs.X86.MemoryModel.SparcTsoFifo.exec_forkJoin h₁ h₂ hP₁ hP₂ hΛ₁ hΛ₂ h₁₀ h₂₀ h₁₂ hs₁ hs₂
    htr hr

/-- The linearisations of `P_T_L(c₁ ∥ c₂)`: the result buffer is empty, and each is the
flush of `L` followed by an interleaving of linearisations of the two sides. -/
theorem par_pt_lin {c₁ c₂ : Cmd Loc Val} {L L' : Buf Loc Val} {P : TPomset Loc Val}
    (hP : (P, L') ∈ (Cmd.par c₁ c₂).pt L) {Λ : List (Act Loc Val)} (hΛ : P.IsLinearization Λ) :
    L' = [] ∧ ∃ (P₁ P₂ : TPomset Loc Val) (τ : List (Act Loc Val ⊕ Act Loc Val)),
      (P₁, []) ∈ c₁.pt [] ∧ (P₂, []) ∈ c₂.pt [] ∧
      Λ = flushActs L ++ τ.map (Sum.elim id id) ∧
      P₁.IsLinearization (τ.filterMap Sum.getLeft?) ∧
      P₂.IsLinearization (τ.filterMap Sum.getRight?) :=
  Proofs.X86.MemoryModel.SparcTsoFifo.par_pt_lin hP hΛ

/-- Conversely, the flush of `L` followed by any interleaving of linearisations of the two
sides linearises a pomset of `P_T_L(c₁ ∥ c₂)`. -/
theorem par_pt_of_interleave {c₁ c₂ : Cmd Loc Val} {P₁ P₂ : TPomset Loc Val}
    (h₁ : (P₁, []) ∈ c₁.pt []) (h₂ : (P₂, []) ∈ c₂.pt []) (L : Buf Loc Val)
    (τ : List (Act Loc Val ⊕ Act Loc Val)) (hl : P₁.IsLinearization (τ.filterMap Sum.getLeft?))
    (hr : P₂.IsLinearization (τ.filterMap Sum.getRight?)) :
    ∃ P : TPomset Loc Val, (P, []) ∈ (Cmd.par c₁ c₂).pt L ∧
      P.IsLinearization (flushActs L ++ τ.map (Sum.elim id id)) :=
  Proofs.X86.MemoryModel.SparcTsoFifo.par_pt_of_interleave h₁ h₂ L τ hl hr

/-- **Fork/join for the `∥` denotation.** Every linearisation `Λ` of a pomset of
`P_T_L(c₁ ∥ c₂)`, with sides without `∥`, tagged with the parent thread `t` for the flush
and fresh threads `t₁ ≠ t₂` for the sides, runs under `ReadsShared` from any state whose
`t` buffer is `L` and whose `t₁`, `t₂` buffers are empty, and ends with all three empty. -/
theorem exec_par_pt {c₁ c₂ : Cmd Loc Val} (h₁ : SingleThread c₁) (h₂ : SingleThread c₂)
    {L L' : Buf Loc Val} {P : TPomset Loc Val} (hP : (P, L') ∈ (Cmd.par c₁ c₂).pt L)
    {Λ : List (Act Loc Val)} (hΛ : P.IsLinearization Λ) {t t₁ t₂ : Tid} (h₁₀ : t₁ ≠ t)
    (h₂₀ : t₂ ≠ t) (h₁₂ : t₁ ≠ t₂) {s : State Tid Loc Val} (hs : s.buffer t = L)
    (hs₁ : s.buffer t₁ = []) (hs₂ : s.buffer t₂ = []) :
    L' = [] ∧ ∃ tr : List (Tid × Act Loc Val), tr.map Prod.snd = Λ ∧
      (∀ p ∈ tr, p.1 = t ∨ p.1 = t₁ ∨ p.1 = t₂) ∧
      (ReadsShared s tr →
        Execution TStep s tr ⟨applyWrites s.memory Λ, Function.update s.buffer t []⟩) :=
  Proofs.X86.MemoryModel.SparcTsoFifo.exec_par_pt h₁ h₂ hP hΛ h₁₀ h₂₀ h₁₂ hs hs₁ hs₂

end Denotation

/-! ## Checked examples -/

namespace Examples


/-- `δ → x̄:=1 → x:=1`, the `P_TSO` pomset of `x := 1`, has the linearisation
`[δ, x̄:=1, x:=1]`. -/
theorem store_lin : storePomset.IsLinearization storeTrace :=
  Silmaril.Proofs.X86.MemoryModel.SparcTsoFifo.Examples.store_lin

/-- `x := 1` on the machine: the store is enqueued, then flushed. -/
theorem store_exec :
    Execution TStep zero (tag false storeTrace)
      ⟨Function.update (fun _ => 0) false 1, fun _ => []⟩ :=
  Silmaril.Proofs.X86.MemoryModel.SparcTsoFifo.Examples.store_exec

/-- Its only observable event is the store. -/
theorem store_observe : observe (tag false storeTrace) = [.store false false (1 : ℤ)] := rfl

/-- §3.3 example: with `x := 3; y := 2` buffered, `x = 3` runs by forwarding. -/
theorem forward_exec : Execution TStep buffered (tag false [.read false 3]) buffered :=
  Silmaril.Proofs.X86.MemoryModel.SparcTsoFifo.Examples.forward_exec

/-- §3.3 example: after flushing `x := 3`, the denotation reads any value; the machine
run exists exactly for `3`. -/
theorem flushRead_exec_iff (v : ℤ) :
    (∃ s', Execution TStep buffered (tag false [.write false 3, .read false v]) s') ↔ v = 3 :=
  Silmaril.Proofs.X86.MemoryModel.SparcTsoFifo.Examples.flushRead_exec_iff v

/-- Store buffering as a tagged run. -/
theorem sb_exec : Execution TStep Silmaril.Memory.TSO.Litmus.initial sbTrace sbFinal :=
  Silmaril.Proofs.X86.MemoryModel.SparcTsoFifo.Examples.sb_exec

/-- The store-buffering outcome `Concurrent` admits, derived from `sb_exec`. -/
theorem sb_concurrent :
    Concurrent WeakStep Silmaril.Memory.TSO.Litmus.initial Silmaril.Memory.SC.Litmus.sbLeft
      Silmaril.Memory.SC.Litmus.sbRight :=
  Silmaril.Proofs.X86.MemoryModel.SparcTsoFifo.Examples.sb_concurrent

end Examples

end Silmaril.X86.MemoryModel.SparcTsoFifo
