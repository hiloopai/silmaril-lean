module

public import Silmaril.Proofs.X86.MemoryModel.SparcTsoFifo.Bridge

/-!
# Checked examples of the FIFO bridge

Concrete pomsets of the buffered denotation, their linearisations and their runs on
the FIFO machine, and the store-buffering litmus test reproduced through tagged traces.
-/

@[expose] public section

namespace Silmaril.Proofs.X86.MemoryModel.SparcTsoFifo.Examples

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset
open Silmaril.X86.MemoryModel.SparcTsoFifo
open Silmaril.Proofs.X86.MemoryModel.SparcTsoFifo
open Silmaril.X86.MemoryModel.SparcTsoFifo.Examples
open Silmaril.X86.MemoryModel.Tso (State Execution WeakStep Concurrent)

theorem store_lin : storePomset.IsLinearization storeTrace := by
  have h₀ := lin_bufPomset_self ([] : Buf Bool ℤ)
  have h₁ := lin_bufPomset_self ([(false, 1)] : Buf Bool ℤ)
  have := IsLinearization.seq_append (IsLinearization.seq_append h₀ (IsLinearization.seq_append (IsLinearization.seq_append
    (IsLinearization.seq_append h₀ (isLinearization_single (Act.skip : Act Bool ℤ))) h₀)
    (isLinearization_single (Act.bufWrite false (1 : ℤ))))) h₁
  simpa [storeTrace] using this

theorem store_mem : storePomset ∈ (Cmd.assign false (.val (1 : ℤ))).ptso :=
  Example33.store_ptso false

/-- `x := 1` on the machine: the store is enqueued, then flushed to memory. -/
theorem store_exec :
    Execution TStep zero (tag false storeTrace)
      ⟨Function.update (fun _ => 0) false 1, fun _ => []⟩ := by
  have hr : ReadsShared zero (tag false storeTrace) := by
    simp [ReadsShared, tag, storeTrace, ReadOk]
  have h := exec_of_pt (Tid := Bool) (s := zero) (t := false)
    (c := .assign false (.val 1)) (by simp [SingleThread]) store_mem store_lin rfl hr
  convert h using 2
  · simp [applyWrites, storeTrace, nextMem, zero]
  · funext t'; by_cases ht : t' = false <;> simp [ht, zero]

/-- The weak-step projection observes exactly the store. -/
theorem store_observe : observe (tag false storeTrace) = [.store false false (1 : ℤ)] := rfl

/-! ## The §3.3 example `P_T_L(x)` with `L = [x:=3, y:=2]` -/

/-- Read `3` by forwarding, flushing nothing: the run leaves the state unchanged. -/
theorem forward_exec : Execution TStep buffered (tag false [.read false 3]) buffered := by
  have hP := Example33.read_noflush (x := false) (y := true) (by decide)
  have hΛ : (seq (seq (Buf.pomset []) (single (Act.read false (3 : ℤ)))) (Buf.pomset ([] :
      Buf Bool ℤ))).IsLinearization [.read false 3] := by
    simpa [flushActs] using IsLinearization.seq_append (IsLinearization.seq_append (lin_bufPomset_self [])
      (isLinearization_single _)) (lin_bufPomset_self [])
  have h := exec_of_vexp_pt (Tid := Bool) (.var false) hP hΛ (s := buffered) (t := false) rfl
    ⟨fun _ _ h hl => by cases h; simp [buffered, Buf.lookup] at hl, trivial⟩
  convert h using 1
  refine state_ext rfl fun t' => ?_
  by_cases ht : t' = false <;> simp [ht, buffered]

/-- The linearisation `x:=3 → x=v` of `Example33.flush_read`. -/
theorem flushRead_lin (v : ℤ) :
    (seq (seq (Buf.pomset [(false, 3)]) (single (Act.read false v))) (Buf.pomset ([] :
      Buf Bool ℤ))).IsLinearization [.write false 3, .read false v] := by
  simpa [flushActs] using IsLinearization.seq_append (IsLinearization.seq_append
    (lin_bufPomset_self [((false, 3) : Bool × ℤ)]) (isLinearization_single _)) (lin_bufPomset_self [])

/-- The denotation allows any value after flushing `x := 3` (`Example33.flush_read`); the
machine run of that linearisation exists exactly when the value is `3`, the memory
after the flush. -/
theorem flushRead_exec_iff (v : ℤ) :
    (∃ s', Execution TStep buffered (tag false [.write false 3, .read false v]) s') ↔ v = 3 := by
  have hb := vexp_pt_sound (.var false) _ _ _ _ _
    (Example33.flush_read (x := false) (y := true) (by decide) v) (flushRead_lin v)
  rw [exists_exec_iff_of_bufRun hb rfl]
  simp [ReadsShared, tag, ReadOk, tnext, nextMem, nextBuf, buffered, Buf.lookup]

/-! ## Store buffering through tagged traces -/

theorem sb_exec : Execution TStep Silmaril.Memory.TSO.Litmus.initial sbTrace sbFinal := by
  refine exec_iff.mpr ⟨fun u => ?_, ?_, ?_⟩
  · cases u
    · exact .cons (.bufWrite _ _ _) (.cons (.read _ _ _ (Or.inr rfl)) (.nil _))
    · exact .cons (.bufWrite _ _ _) (.cons (.read _ _ _ (Or.inr rfl)) (.nil _))
  · simp [ReadsShared, sbTrace, ReadOk, tnext, nextMem, nextBuf, Buf.lookup,
      Silmaril.Memory.TSO.Litmus.initial, Silmaril.Memory.TSO.embed,
      Silmaril.Memory.SC.Litmus.initial]
  · rfl

/-- The store-buffering outcome, derived through the bridge from `sb_exec`. -/
theorem sb_concurrent :
    Concurrent WeakStep Silmaril.Memory.TSO.Litmus.initial Silmaril.Memory.SC.Litmus.sbLeft
      Silmaril.Memory.SC.Litmus.sbRight :=
  concurrent_of_tagged (t₁ := false) (t₂ := true) (by decide) sb_exec (by decide)

end Silmaril.Proofs.X86.MemoryModel.SparcTsoFifo.Examples
