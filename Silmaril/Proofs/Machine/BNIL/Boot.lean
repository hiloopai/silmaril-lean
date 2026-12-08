module

public import Silmaril.Machine.BNIL.VeIRBoot
public import Silmaril.Proofs.Machine.BNIL.World

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.Simulation

open Silmaril.Machine.BNIL VeIR.Plan VeIRSound
open VeIRCore (decodeWire expectedSnapshot)

private theorem initialize_prefix (size : Nat) (small : size < 2^60) (f : Nat → Nat)
    (n : Nat) (fits : n ≤ size) :
    ∃ h, evalWrites size (fun _ => none) (fun _ => none)
      ((List.range n).map fun i => (num i, num (f i))) = .ok h ∧
      ∀ i, i < n → h i = some (f i).toUInt64 := by
  induction n with
  | zero => exact ⟨_, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨h, init, cells⟩ := ih (by omega)
    refine ⟨h.put n (f n).toUInt64, ?_, ?_⟩
    · rw [List.range_succ, List.map_append, evalWrites_append, init]
      simp only [List.map_cons, List.map_nil, evalWrites, eval_num, bind, Except.bind,
        toNat_word (show n < 2^64 by omega), show n < size by omega, ite_true]
    · intro i hi
      by_cases eq : i = n
      · simp [Heap.put, eq]
      · simp [Heap.put, eq, cells i (by omega)]

theorem boot_sound (c : Config) (small : c.size < 2^60) :
    ∃ h, evalWrites c.size (fun _ => none) (fun _ => none) (boot c) = .ok h ∧
      World c h {} [] := by
  have fits : c.output ≤ c.size := Nat.le_add_right _ _
  obtain ⟨h, ok, cells⟩ := initialize_prefix c.size small
    (fun i => if c.byteBase ≤ i ∧ i < c.count then 256 else 0) c.output fits
  have hbase : 0 < c.byteBase := by unfold Config.byteBase; omega
  have count : c.count = c.byteBase + c.layout.totalSize := rfl
  have output : c.output = c.count + 1 + 3 * c.capacity := rfl
  refine ⟨h, ok, ?_, by simp, ?_, TraceAt.empty c.calls ?_ ?_⟩
  · rw [cells 0 (by omega), ite_eq_right (by omega)]
    rfl
  · intro i b hb
    change (expectedSnapshot c.layout {})[i]? = some b at hb
    rw [snapshot_empty, List.getElem?_replicate] at hb
    split at hb
    · cases hb
      rw [cells _ (by omega), ite_eq_left (by omega)]
      rfl
    · contradiction
  · rw [cells _ (by omega), ite_eq_right (by omega)]
    rfl
  · intro i hi
    rw [cells _ (by omega), ite_eq_right (by omega)]
    rfl

private theorem readSpan_ok {h : Heap} {n base : Nat} {xs : List UInt64}
    (len : xs.length = n) (fits : base + n ≤ 2^64)
    (read : ∀ i v, xs[i]? = some v → h (base + i) = some v) :
    (readSpan base n).mapM (Scalar.eval h) = .ok xs := by
  subst n
  induction xs generalizing base with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons] at fits
    have hd := read 0 x rfl
    rw [Nat.add_zero] at hd
    have tail : ∀ i v, xs[i]? = some v → h (base + 1 + i) = some v := by
      intro i v hv
      rw [show base + 1 + i = base + (i+1) by omega]
      exact read (i + 1) v hv
    simp only [List.length_cons, readSpan, List.range'_succ, List.map_cons, List.mapM_cons,
      eval_cell (by omega) hd]
    rw [show ((List.range' (base + 1) xs.length).map cell).mapM (Scalar.eval h) =
      .ok xs from ih tail (by omega)]
    rfl

theorem finish_sound {c : Config} {h : Heap} {state : State} {rets : List UInt64}
    (world : World c h state rets) (len : rets.length = c.calls.length) (small : c.size < 2^60) :
    ∃ words, (finish c).eval c.size h = .ok (.ret words) ∧ words.length = c.output ∧
      decodeWire c.layout c.calls c.capacity words =
        .ok (false, rets.toArray, expectedSnapshot c.layout state.memory, state.trace) := by
  obtain ⟨words, padding, pref, slots, trace⟩ := world.trace.data
  have base : c.byteBase = 1 + c.calls.length := rfl
  have count : c.count = c.byteBase + c.layout.totalSize := rfl
  have fits : c.count + 1 + 3 * c.capacity ≤ c.size := Nat.le_add_right _ _
  have snapshot := expectedSnapshot_length c.layout state.memory
  have retReads := readSpan_ok len (by omega) world.results
  have byteReads := readSpan_ok (h := h) (base := c.byteBase)
    (show ((expectedSnapshot c.layout state.memory).map snapshotWord).length =
      c.layout.totalSize by rw [List.length_map, snapshot]) (by omega) (by
        intro i v hv
        rw [List.getElem?_map] at hv
        cases he : (expectedSnapshot c.layout state.memory)[i]? with
        | none => simp [he] at hv
        | some b =>
          simp [he] at hv
          subst v
          exact world.bytes i b he)
  have traceReads := readSpan_ok (h := h) (base := c.count + 1) slots (by omega) (by
    intro i v hv
    obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hv
    exact (trace i (by omega)).trans hv)
  refine ⟨_, ?_, ?_, pref.decode false rets.toArray _ padding (by simpa) snapshot (by omega) slots⟩
  · simp only [finish, Exit.eval, packWire, List.mapM_append, List.mapM_cons,
      List.mapM_nil, eval_cell (by decide) world.flag, retReads, byteReads,
      eval_cell (by omega) world.trace.count_eq, traceReads, bind, Except.bind, pure, Except.pure]
    rfl
  · simp only [packWire, List.length_append, List.length_cons, List.length_nil,
      List.length_map, snapshot, Config.output]
    rw [List.length_append] at slots
    omega

private theorem zero_words (h : Heap) (n : Nat) :
    (List.replicate n (num 0)).mapM (Scalar.eval h) = .ok (List.replicate n 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.mapM_cons, eval_num, ih]
    rfl

theorem trapped_sound (c : Config) (h : Heap) (small : c.size < 2^60) :
    ∃ words, (trapped c).eval c.size h = .ok (.ret words) ∧ words.length = c.output ∧
      ∃ returns bytes events, decodeWire c.layout c.calls c.capacity words =
        .ok (true, returns, bytes, events) := by
  have fits : c.count + 1 + 3 * c.capacity ≤ c.size := Nat.le_add_right _ _
  have output : c.output = c.count + 1 + 3 * c.capacity := rfl
  refine ⟨1 :: List.replicate (c.output - 1) 0, ?_, ?_, Array.replicate c.calls.length 0,
    List.replicate c.layout.totalSize (some 0), #[], ?_⟩
  · rw [trapped, Exit.eval, List.mapM_cons, eval_num, zero_words]
    rfl
  · rw [List.length_cons, List.length_replicate]
    omega
  · have decoded := (TracePrefix.empty c.calls).decode true (Array.replicate c.calls.length 0)
      (List.replicate c.layout.totalSize (some 0)) (List.replicate (3 * c.capacity) 0)
      (layout := c.layout) (capacity := c.capacity) (by simp) (by simp) (by omega) (by simp)
    have count : c.count = 1 + c.calls.length + c.layout.totalSize := rfl
    have eq : c.output - 1 = c.calls.length + c.layout.totalSize + 1 + 3 * c.capacity := by omega
    rw [eq, ← List.replicate_append_replicate, ← List.replicate_append_replicate,
      ← List.replicate_append_replicate]
    simp only [packWire, Array.toList_replicate, List.map_replicate, List.cons_append,
      List.nil_append] at decoded
    exact decoded

end Silmaril.Proofs.Machine.BNIL.Simulation
