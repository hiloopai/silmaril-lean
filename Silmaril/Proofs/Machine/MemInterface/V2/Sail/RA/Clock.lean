module

public import Silmaril.Machine.MemInterface.V2.Sail.RA.Defs

/-!
Assign timestamps to occurrences in a finite, drained FIFO execution.
Going backwards, undo a flush by restoring its numbered head. Undo an
enqueue by removing the last entry and reading off its future flush number.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RA.Proofs

open Silmaril.X86.MemoryModel.Tso

variable {T : Type}

structure Slot where
  time : Nat
  entry : Nat × List Byte

abbrev Buffers (T : Type) := T → List Slot

def erase (m : Mem) (b : Buffers T) : XState T :=
  ⟨m, fun t => (b t).map Slot.entry⟩

def Ordered (k : Nat) (ws : List Slot) : Prop :=
  (∀ w ∈ ws, k < w.time) ∧ ws.Pairwise (fun w v => w.time < v.time)

structure Valid (k : Nat) (b : Buffers T) : Prop where
  ordered : ∀ t, Ordered k (b t)
  apart : ∀ t u, t ≠ u → ∀ w ∈ b t, ∀ v ∈ b u, w.time ≠ v.time

variable [DecidableEq T]

/-- Flushes consume consecutive numbers. Each visible store knows its
future number, even if another thread flushes first. -/
inductive Tagged : Nat → Mem → Buffers T → List (XEvent T) → Mem → Prop
  | done (k m) : Tagged k m (fun _ => []) [] m
  | load {k m b es u t a bs} (ordered : Ordered k (b t))
      (data : readView (erase m b) t a bs.length = some bs)
      (tail : Tagged k m b es u) : Tagged k m b (.load t a bs :: es) u
  | fence {k m b es u t} (empty : b t = []) (tail : Tagged k m b es u) :
      Tagged k m b (.fence t :: es) u
  | store {k m b es u t} (w : Slot) (later : k < w.time)
      (last : ∀ v ∈ b t, v.time < w.time) (free : ∀ j v, v ∈ b j → v.time ≠ w.time)
      (tail : Tagged k m (Function.update b t (b t ++ [w])) es u) :
      Tagged k m b (.store t w.entry.1 w.entry.2 :: es) u
  | flush {k m b es u t a bs}
      (tail : Tagged (k + 1) (writeMem m a bs) b es u) :
      Tagged k m (Function.update b t (⟨k + 1, (a, bs)⟩ :: b t)) es u

private def Numbered (s : XState T) (es : List (XEvent T)) (u : Mem) : Prop :=
  ∀ k, ∃ b, erase s.memory b = s ∧ Valid k b ∧ Tagged k s.memory b es u

private theorem prepend_valid {k : Nat} {b : Buffers T} (h : Valid (k + 1) b)
    (t : T) (p : Nat × List Byte) :
    Valid k (Function.update b t (⟨k + 1, p⟩ :: b t)) := by
  constructor
  · intro j
    obtain ⟨lt, ord⟩ := h.ordered j
    have less : ∀ w ∈ b j, k < w.time := fun w hw => (Nat.lt_succ_self k).trans (lt w hw)
    by_cases eq : j = t
    · subst j
      simp only [Function.update_self, Ordered, List.forall_mem_cons, List.pairwise_cons]
      exact ⟨⟨Nat.lt_succ_self k, less⟩, lt, ord⟩
    · rw [Function.update_of_ne eq]
      exact ⟨less, ord⟩
  · intro i j ne w hw v hv
    by_cases hi : i = t
    · subst i
      rw [Function.update_of_ne (Ne.symm ne)] at hv
      rw [Function.update_self, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact ((h.ordered j).1 v hv).ne
      · exact h.apart _ _ ne _ hw _ hv
    · rw [Function.update_of_ne hi] at hw
      by_cases hj : j = t
      · subst j
        rw [Function.update_self, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact ((h.ordered i).1 w hw).ne'
        · exact h.apart _ _ ne _ hw _ hv
      · rw [Function.update_of_ne hj] at hv
        exact h.apart _ _ ne _ hw _ hv

private theorem unflush {s v : XState T} {es : List (XEvent T)} {u : Mem}
    (h : XFlush s v) (tail : Numbered v es u) : Numbered s es u := by
  cases h with
  | head t a bs rest eq =>
    intro k
    obtain ⟨b, er, ok, path⟩ := tail (k + 1)
    refine ⟨_, ?_, prepend_valid ok t (a, bs), .flush path⟩
    have buf := congrArg XState.buffer er
    change (fun j => (b j).map Slot.entry) = Function.update s.buffer t rest at buf
    unfold erase
    congr 1
    funext j
    have hj := congrFun buf j
    by_cases ht : j = t
    · subst j
      simp only [Function.update_self] at hj
      simp [eq, hj]
    · simpa [ht] using hj

private theorem unflushes {s v : XState T} {es : List (XEvent T)} {u : Mem}
    (h : XFlushes s v) (tail : Numbered v es u) : Numbered s es u := by
  induction h with
  | refl => exact tail
  | tail _ step ih => exact ih (unflush step tail)

private theorem unstore (s : XState T) (t : T) (a : Nat) (bs : List Byte)
    {es : List (XEvent T)} {u : Mem} (tail : Numbered (enqueue s t a bs) es u) :
    Numbered s (.store t a bs :: es) u := by
  intro k
  obtain ⟨b, er, ok, path⟩ := tail k
  have buf := congrArg XState.buffer er
  change (fun j => (b j).map Slot.entry) = Function.update s.buffer t (s.buffer t ++ [(a, bs)]) at buf
  have ht : (b t).map Slot.entry = s.buffer t ++ [(a, bs)] := by simpa using congrFun buf t
  obtain ⟨rest, ws, eq, old, hw⟩ := List.map_eq_append_iff.mp ht
  obtain ⟨w, rfl, entry⟩ := List.map_eq_singleton_iff.mp hw
  let c := Function.update b t rest
  have back : Function.update c t (c t ++ [w]) = b := by
    simp [c, ← eq]
  have sub (j : T) (v : Slot) (hv : v ∈ c j) : v ∈ b j := by
    by_cases h : j = t
    · subst j
      simp only [c, Function.update_self] at hv
      simp [eq, hv]
    · simpa [c, h] using hv
  have present : w ∈ b t := by simp [eq]
  have ord := (ok.ordered t).2
  rw [eq, List.pairwise_append] at ord
  have last : ∀ v ∈ c t, v.time < w.time := by
    simp only [c, Function.update_self]
    exact fun v hv => ord.2.2 v hv w (by simp)
  have free (j : T) (v : Slot) (hv : v ∈ c j) : v.time ≠ w.time := by
    by_cases h : j = t
    · subst j
      exact (last v hv).ne
    · exact ok.apart j t h v (sub j v hv) w present
  refine ⟨c, ?_, ?_, ?_⟩
  · unfold erase
    congr 1
    funext j
    by_cases h : j = t
    · simpa [h, c] using old
    · simpa [h, c] using congrFun buf j
  · constructor
    · intro j
      refine ⟨fun v hv => (ok.ordered j).1 v (sub j v hv), ?_⟩
      by_cases h : j = t
      · simpa [h, c] using ord.1
      · simpa [h, c] using (ok.ordered j).2
    · exact fun i j ne v hv z hz => ok.apart i j ne v (sub i v hv) z (sub j z hz)
  · change Tagged k s.memory b es u at path
    rw [← back] at path
    simpa [entry] using Tagged.store w ((ok.ordered t).1 w present) last free path

private theorem number {s v : XState T} {es : List (XEvent T)}
    (h : Execution XWeakStep s es v) (empty : ∀ t, v.buffer t = [])
    (ordinary : ∀ t a xs ys, .rmw t a xs ys ∉ es) : Numbered s es v.memory := by
  induction h with
  | nil s =>
    intro k
    refine ⟨fun _ => [], ?_, ⟨by simp [Ordered], by simp⟩, .done ..⟩
    unfold erase
    congr 1
    funext j
    exact (empty j).symm
  | cons h _ ih =>
    obtain ⟨x, y, pre, instr, post⟩ := h
    apply unflushes pre
    have tail := unflushes post (ih empty (fun t a xs ys mem =>
      ordinary t a xs ys (List.mem_cons_of_mem _ mem)))
    cases instr with
    | rmw => exact (ordinary _ _ _ _ (List.mem_cons_self ..)).elim
    | store => exact unstore _ _ _ _ tail
    | load t a bs data =>
      intro k
      obtain ⟨b, er, ok, path⟩ := tail k
      exact ⟨b, er, ok, .load (ok.ordered t) (er.symm ▸ data) path⟩
    | fence t ht =>
      intro k
      obtain ⟨b, er, ok, path⟩ := tail k
      have hb := (congrArg (fun s => s.buffer t) er).trans ht
      exact ⟨b, er, ok, .fence (List.map_eq_nil_iff.mp hb) path⟩

theorem tagged {m : Mem} {v : XState T} {es : List (XEvent T)}
    (h : Execution XWeakStep (xembed m) es v) (empty : ∀ t, v.buffer t = [])
    (ordinary : ∀ t a xs ys, .rmw t a xs ys ∉ es) :
    Tagged 0 m (fun _ => []) es v.memory := by
  obtain ⟨b, er, _, path⟩ := number h empty ordinary 0
  have eq : b = fun _ => [] := funext fun t =>
    List.map_eq_nil_iff.mp (congrArg (fun s => s.buffer t) er)
  exact eq ▸ path

end Silmaril.Machine.MemInterface.V2.Sail.RA.Proofs
