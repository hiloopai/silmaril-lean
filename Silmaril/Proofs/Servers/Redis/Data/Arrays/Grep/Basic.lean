module

public import Silmaril.Servers.Redis.Data.Arrays.Grep.Defs
import Silmaril.Servers.Redis.Data.Arrays.Scan.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.Data.Arrays.Grep

open Silmaril.Servers.Redis (Key Bytes)
open Silmaril.Servers.Redis.Data
open Silmaril.Servers.Redis.Data.Arrays
open Silmaril.Servers.Redis.Data.Arrays.Scan (checkLimit window truncate pairReply scan)
open Silmaril.Servers.Redis.Data.Arrays.Grep

/-! ## Check order -/

theorem grep_start_error (store : Store) (key : Key) {start : Int} (stop : Int)
    (pattern : Bytes) (withValues : Bool) (limit : Option Int) {reason : Arrays.Error}
    (h : parseIndex start = .error reason) :
    grep store key start stop pattern withValues limit = .error (.base reason) := by
  simp [grep, h, Except.mapError, bind, Except.bind]

theorem grep_stop_error (store : Store) (key : Key) {start stop : Int} (pattern : Bytes)
    (withValues : Bool) (limit : Option Int) {first : Nat} {reason : Arrays.Error}
    (hs : parseIndex start = .ok first) (h : parseIndex stop = .error reason) :
    grep store key start stop pattern withValues limit = .error (.base reason) := by
  simp [grep, hs, h, Except.mapError, bind, Except.bind]

theorem grep_limit_error (store : Store) (key : Key) {start stop : Int} (pattern : Bytes)
    (withValues : Bool) {limit : Option Int} {first last : Nat} {reason : Grep.Error}
    (hs : parseIndex start = .ok first) (ht : parseIndex stop = .ok last)
    (h : checkLimit limit = .error reason) :
    grep store key start stop pattern withValues limit = .error reason := by
  simp [grep, hs, ht, h, Except.mapError, bind, Except.bind]

theorem grep_ok_args {store : Store} {key : Key} {start stop : Int} {pattern : Bytes}
    {withValues : Bool} {limit : Option Int} {first last : Nat} {remaining : Option Nat}
    (hs : parseIndex start = .ok first) (ht : parseIndex stop = .ok last)
    (hl : checkLimit limit = .ok remaining) :
    grep store key start stop pattern withValues limit =
      match store key with
      | none => .ok (.array [])
      | some (.array array) =>
        .ok (.array ((truncate remaining (selected pattern (window array first last))).map
          (hitReply withValues)))
      | some _ => .error (.base .wrongType) := by
  cases hk : store key with
  | none =>
    cases remaining <;> simp [grep, hs, ht, hl, Except.mapError, bind, Except.bind,
      execute.lookup, hk, pure, Except.pure, window, truncate, selected]
  | some value =>
    cases value <;> simp [grep, hs, ht, hl, Except.mapError, bind, Except.bind,
      execute.lookup, hk, pure, Except.pure]

/-- ARGREP fails exactly when ARSCAN over the same key, endpoints and LIMIT fails, with the
same error. -/
theorem grep_error_iff_scan (store : Store) (key : Key) (start stop : Int) (pattern : Bytes)
    (withValues : Bool) (limit : Option Int) (reason : Grep.Error) :
    grep store key start stop pattern withValues limit = .error reason ↔
      scan store key start stop limit = .error reason := by
  cases hs : parseIndex start with
  | error e =>
    rw [grep_start_error _ _ _ _ _ _ hs, Scan.scan_start_error _ _ _ _ hs]
  | ok first =>
    cases ht : parseIndex stop with
    | error e =>
      rw [grep_stop_error _ _ _ _ _ hs ht, Scan.scan_stop_error _ _ _ hs ht]
    | ok last =>
      cases hl : checkLimit limit with
      | error e =>
        rw [grep_limit_error _ _ _ _ hs ht hl, Scan.scan_limit_error _ _ hs ht hl]
      | ok remaining =>
        rw [grep_ok_args hs ht hl, Scan.scan_ok_args hs ht hl]
        cases store key with
        | none => simp
        | some value => cases value <;> simp

/-! ## Selection -/

theorem mem_selected (pattern : Bytes) (pairs : List (Nat × Bytes)) (entry : Nat × Bytes) :
    entry ∈ selected pattern pairs ↔ entry ∈ pairs ∧ entry.2 = pattern := by
  simp [selected, List.mem_filter]

/-- Selecting from the traversal is the traversal of the matching entries alone. -/
theorem selected_window (pattern : Bytes) (array : SparseArray) (start stop : Nat) :
    selected pattern (window array start stop) =
      window ⟨array.entries.filter fun entry => decide (entry.2 = pattern)⟩ start stop := by
  unfold selected window
  split
  · simp only [List.filter_filter, Bool.and_comm]
  · simp only [List.filter_reverse, List.filter_filter, Bool.and_comm]

theorem mem_selected_window_iff_readSlot {array : SparseArray} (hv : Valid array)
    (pattern : Bytes) (start stop index : Nat) (value : Bytes) :
    (index, value) ∈ selected pattern (window array start stop) ↔
      value = pattern ∧ min start stop ≤ index ∧ index ≤ max start stop ∧
        execute.readSlot array index = .bulk pattern := by
  rw [mem_selected, Scan.mem_window_iff_readSlot hv]
  constructor
  · rintro ⟨⟨a, b, c⟩, rfl⟩; exact ⟨rfl, a, b, c⟩
  · rintro ⟨rfl, a, b, c⟩; exact ⟨⟨a, b, c⟩, rfl⟩

/-- The matching entries form a valid array, unless there are none. -/
private theorem valid_filter {array : SparseArray} (hv : Valid array) (pattern : Bytes)
    (hne : array.entries.filter (fun entry => decide (entry.2 = pattern)) ≠ []) :
    Valid ⟨array.entries.filter fun entry => decide (entry.2 = pattern)⟩ :=
  ⟨hne, hv.2.1.filter _, fun entry he => hv.2.2 entry (List.mem_of_mem_filter he)⟩

private theorem selected_window_nil {array : SparseArray} {pattern : Bytes}
    (start stop : Nat)
    (hne : array.entries.filter (fun entry => decide (entry.2 = pattern)) = []) :
    selected pattern (window array start stop) = [] := by
  rw [selected_window, hne]
  unfold window
  split <;> simp

private theorem eq_nil_of_members {array : SparseArray} {pattern : Bytes}
    {pairs : List (Nat × Bytes)} {inRange : Nat → Prop}
    (hne : array.entries.filter (fun entry => decide (entry.2 = pattern)) = [])
    (members : ∀ entry, entry ∈ pairs ↔
      entry ∈ array.entries ∧ entry.2 = pattern ∧ inRange entry.1) :
    pairs = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun entry he => ?_
  have ⟨a, b, _⟩ := (members entry).1 he
  have : entry ∈ array.entries.filter (fun entry => decide (entry.2 = pattern)) :=
    List.mem_filter.mpr ⟨a, by simpa using b⟩
  simp [hne] at this

theorem selected_unique_ascending {array : SparseArray} {start stop : Nat} (hv : Valid array)
    (h : start ≤ stop) (pattern : Bytes) {pairs : List (Nat × Bytes)}
    (members : ∀ entry, entry ∈ pairs ↔
      entry ∈ array.entries ∧ entry.2 = pattern ∧ start ≤ entry.1 ∧ entry.1 ≤ stop)
    (ordered : pairs.Pairwise (fun left right => left.1 < right.1)) :
    pairs = selected pattern (window array start stop) := by
  by_cases hne : array.entries.filter (fun entry => decide (entry.2 = pattern)) = []
  · rw [selected_window_nil start stop hne]
    exact eq_nil_of_members (inRange := fun i => start ≤ i ∧ i ≤ stop) hne members
  · rw [selected_window]
    refine Scan.window_unique_ascending (valid_filter hv pattern hne) h (fun entry => ?_) ordered
    rw [members, List.mem_filter, decide_eq_true_iff]
    exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩

theorem selected_unique_descending {array : SparseArray} {start stop : Nat} (hv : Valid array)
    (h : stop < start) (pattern : Bytes) {pairs : List (Nat × Bytes)}
    (members : ∀ entry, entry ∈ pairs ↔
      entry ∈ array.entries ∧ entry.2 = pattern ∧ stop ≤ entry.1 ∧ entry.1 ≤ start)
    (ordered : pairs.Pairwise (fun left right => right.1 < left.1)) :
    pairs = selected pattern (window array start stop) := by
  by_cases hne : array.entries.filter (fun entry => decide (entry.2 = pattern)) = []
  · rw [selected_window_nil start stop hne]
    exact eq_nil_of_members (inRange := fun i => stop ≤ i ∧ i ≤ start) hne members
  · rw [selected_window]
    refine Scan.window_unique_descending (valid_filter hv pattern hne) h (fun entry => ?_)
      ordered
    rw [members, List.mem_filter, decide_eq_true_iff]
    exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩

/-- With WITHVALUES every returned value is the pattern itself. -/
theorem selected_map_hitReply_true (pattern : Bytes) (pairs : List (Nat × Bytes)) :
    (selected pattern pairs).map (hitReply true) =
      (selected pattern pairs).map fun entry => .array [.integer entry.1, .bulk pattern] := by
  refine List.map_congr_left fun entry he => ?_
  have := ((mem_selected pattern pairs entry).1 he).2
  simp [hitReply, pairReply, this]

/-! ## LIMIT -/

theorem grep_limit (store : Store) (key : Key) (start stop : Int) (pattern : Bytes)
    (withValues : Bool) {count : Int} (pos : 0 < count) (fits : count < 2 ^ 63) :
    grep store key start stop pattern withValues (some count) =
      match grep store key start stop pattern withValues none with
      | .ok (.array hits) => .ok (.array (hits.take count.toNat))
      | other => other := by
  have hl : checkLimit (some count) = .ok (some count.toNat) :=
    (Scan.checkLimit_some_eq_ok count count.toNat).mpr ⟨pos, fits, rfl⟩
  have hn : checkLimit none = .ok none := rfl
  cases hs : parseIndex start with
  | error reason => simp [grep_start_error _ _ _ _ _ _ hs]
  | ok first =>
    cases ht : parseIndex stop with
    | error reason => simp [grep_stop_error _ _ _ _ _ hs ht]
    | ok last =>
      rw [grep_ok_args hs ht hl, grep_ok_args hs ht hn]
      cases store key with
      | none => simp
      | some value => cases value <;> simp [truncate, List.map_take]

/-! ## Agreement with ARSCAN -/

/-- On the same endpoints without LIMIT, the WITHVALUES reply is a sublist of ARSCAN's: the
same pairs, in the same order, with the non-matching ones left out. -/
theorem grep_withValues_sublist_scan {store : Store} {key : Key} {start stop : Int}
    {pattern : Bytes} {items hits : List Reply}
    (hs : scan store key start stop none = .ok (.array items))
    (hg : grep store key start stop pattern true none = .ok (.array hits)) :
    hits.Sublist items := by
  have hn : checkLimit none = .ok none := rfl
  cases h1 : parseIndex start with
  | error reason => rw [grep_start_error _ _ _ _ _ _ h1] at hg; cases hg
  | ok first =>
    cases h2 : parseIndex stop with
    | error reason => rw [grep_stop_error _ _ _ _ _ h1 h2] at hg; cases hg
    | ok last =>
      rw [grep_ok_args h1 h2 hn] at hg
      rw [Scan.scan_ok_args h1 h2 hn] at hs
      cases hk : store key with
      | none =>
        rw [hk] at hg; cases hg; exact List.nil_sublist _
      | some value =>
        rw [hk] at hg hs
        cases value <;> simp only [Except.ok.injEq, Reply.array.injEq, reduceCtorEq] at hg hs
        rw [← hg, ← hs]
        exact (List.filter_sublist).map pairReply

/-! ## Steps -/

theorem error_preserves_store {store next : Store} {command : Grep.Command}
    {reason : Grep.Error} (h : Grep.step store command = (.error reason, next)) :
    next = store := by
  cases command with
  | base command => exact Scan.error_preserves_store h
  | argrep => simp only [Grep.step, Prod.mk.injEq] at h; exact h.2.symm

end Silmaril.Proofs.Servers.Redis.Data.Arrays.Grep

end
