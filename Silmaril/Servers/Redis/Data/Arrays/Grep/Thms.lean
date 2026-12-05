module

public import Silmaril.Servers.Redis.Data.Arrays.Grep.Defs
import Silmaril.Servers.Redis.Data.Arrays.Scan.Thms
import Silmaril.Proofs.Servers.Redis.Data.Arrays.Grep.Basic

public section

namespace Silmaril.Servers.Redis.Data.Arrays

namespace Grep

open Scan (checkLimit window truncate pairReply scan)

/-! ## Legacy forms -/

/-- Every ARSCAN and landed array form is exactly its `Scan.step`: same reply, same error,
same store. -/
theorem step_base (store : Store) (command : Scan.Command) :
    step store (.base command) = Scan.step store command := rfl

/-- So a landed array form keeps its semantics, errors wrapped in `Error.base`. -/
theorem step_base_base (store : Store) (command : Arrays.Command) :
    step store (.base (.base command)) =
      ((Arrays.step store command).1.mapError .base, (Arrays.step store command).2) := rfl

theorem step_base_arscan (store : Store) (key : Key) (start stop : Int) (limit : Option Int) :
    step store (.base (.arscan key start stop limit)) =
      (scan store key start stop limit, store) := rfl

theorem error_preserves_store {store next : Store} {command : Command} {reason : Error}
    (h : step store command = (.error reason, next)) : next = store :=
  Proofs.Servers.Redis.Data.Arrays.Grep.error_preserves_store h

/-! ## ARGREP never writes -/

/-- The store after ARGREP is the store before it, whatever the reply or error. -/
theorem step_store (store : Store) (key : Key) (start stop : Int) (pattern : Bytes)
    (withValues : Bool) (limit : Option Int) :
    (step store (.argrep key start stop pattern withValues limit)).2 = store := rfl

theorem step_argrep (store : Store) (key : Key) (start stop : Int) (pattern : Bytes)
    (withValues : Bool) (limit : Option Int) :
    step store (.argrep key start stop pattern withValues limit) =
      (grep store key start stop pattern withValues limit, store) := rfl

/-- Every key, the searched one included, keeps its value. -/
theorem step_other (store : Store) (key other : Key) (start stop : Int) (pattern : Bytes)
    (withValues : Bool) (limit : Option Int) :
    (step store (.argrep key start stop pattern withValues limit)).2 other = store other := rfl

/-! ## Argument checks, before the key lookup -/

/-- A bad `start` is the reply whatever `end`, the pattern, WITHVALUES, LIMIT and the key are,
missing and wrong-type keys included. -/
theorem grep_start_error (store : Store) (key : Key) {start : Int} (stop : Int)
    (pattern : Bytes) (withValues : Bool) (limit : Option Int) {reason : Arrays.Error}
    (h : parseIndex start = .error reason) :
    grep store key start stop pattern withValues limit = .error (.base reason) :=
  Proofs.Servers.Redis.Data.Arrays.Grep.grep_start_error store key stop pattern withValues
    limit h

/-- Then a bad `end`, whatever LIMIT and the key are. -/
theorem grep_stop_error (store : Store) (key : Key) {start stop : Int} (pattern : Bytes)
    (withValues : Bool) (limit : Option Int) {first : Nat} {reason : Arrays.Error}
    (hs : parseIndex start = .ok first) (h : parseIndex stop = .error reason) :
    grep store key start stop pattern withValues limit = .error (.base reason) :=
  Proofs.Servers.Redis.Data.Arrays.Grep.grep_stop_error store key pattern withValues limit hs h

/-- Then a bad LIMIT, whatever the key is. -/
theorem grep_limit_error (store : Store) (key : Key) {start stop : Int} (pattern : Bytes)
    (withValues : Bool) {limit : Option Int} {first last : Nat} {reason : Error}
    (hs : parseIndex start = .ok first) (ht : parseIndex stop = .ok last)
    (h : checkLimit limit = .error reason) :
    grep store key start stop pattern withValues limit = .error reason :=
  Proofs.Servers.Redis.Data.Arrays.Grep.grep_limit_error store key pattern withValues hs ht h

/-! ## The key lookup -/

/-- Once the arguments pass: an empty reply on a missing key, WRONGTYPE on a non-array value,
else the matching pairs of the traversal, cut by LIMIT after the match, each replied as its
index or, with WITHVALUES, as `[index, value]`. -/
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
      | some _ => .error (.base .wrongType) :=
  Proofs.Servers.Redis.Data.Arrays.Grep.grep_ok_args hs ht hl

/-- ARGREP fails exactly when ARSCAN on the same key, endpoints and LIMIT fails, with the same
error: the pattern and WITHVALUES never change whether or how it fails. -/
theorem grep_error_iff_scan (store : Store) (key : Key) (start stop : Int) (pattern : Bytes)
    (withValues : Bool) (limit : Option Int) (reason : Error) :
    grep store key start stop pattern withValues limit = .error reason ↔
      scan store key start stop limit = .error reason :=
  Proofs.Servers.Redis.Data.Arrays.Grep.grep_error_iff_scan store key start stop pattern
    withValues limit reason

/-! ## The selection -/

/-- A pair is selected exactly when it is in the list and its bytes are the pattern, byte for
byte: no case folding, no numeric normalization, NUL bytes included. -/
theorem mem_selected (pattern : Bytes) (pairs : List (Nat × Bytes)) (entry : Nat × Bytes) :
    entry ∈ selected pattern pairs ↔ entry ∈ pairs ∧ entry.2 = pattern :=
  Proofs.Servers.Redis.Data.Arrays.Grep.mem_selected pattern pairs entry

/-- The selection keeps the traversal order. -/
theorem selected_sublist (pattern : Bytes) (pairs : List (Nat × Bytes)) :
    (selected pattern pairs).Sublist pairs := List.filter_sublist

/-- Selecting from the traversal is the traversal of the matching entries alone. -/
theorem selected_window (pattern : Bytes) (array : SparseArray) (start stop : Nat) :
    selected pattern (window array start stop) =
      window ⟨array.entries.filter fun entry => decide (entry.2 = pattern)⟩ start stop :=
  Proofs.Servers.Redis.Data.Arrays.Grep.selected_window pattern array start stop

/-- The matches are exactly the in-range indices where ARGET's slot read gives the pattern's
bytes. A hole is never a match, not even for the empty pattern; an occupied empty value matches
the empty pattern. -/
theorem mem_selected_window_iff_readSlot {array : SparseArray} (hv : Valid array)
    (pattern : Bytes) (start stop index : Nat) (value : Bytes) :
    (index, value) ∈ selected pattern (window array start stop) ↔
      value = pattern ∧ min start stop ≤ index ∧ index ≤ max start stop ∧
        execute.readSlot array index = .bulk pattern :=
  Proofs.Servers.Redis.Data.Arrays.Grep.mem_selected_window_iff_readSlot hv pattern start stop
    index value

theorem selected_ascending {array : SparseArray} {start stop : Nat} (hv : Valid array)
    (h : start ≤ stop) (pattern : Bytes) :
    (selected pattern (window array start stop)).Pairwise
      (fun left right => left.1 < right.1) :=
  (Scan.window_ascending hv h).sublist (selected_sublist pattern _)

theorem selected_descending {array : SparseArray} {start stop : Nat} (hv : Valid array)
    (h : stop < start) (pattern : Bytes) :
    (selected pattern (window array start stop)).Pairwise
      (fun left right => right.1 < left.1) :=
  (Scan.window_descending hv h).sublist (selected_sublist pattern _)

/-- The selection is the only strictly ascending list of exactly the occupied pairs in
`[start, stop]` whose bytes are the pattern. -/
theorem selected_unique_ascending {array : SparseArray} {start stop : Nat} (hv : Valid array)
    (h : start ≤ stop) (pattern : Bytes) {pairs : List (Nat × Bytes)}
    (members : ∀ entry, entry ∈ pairs ↔
      entry ∈ array.entries ∧ entry.2 = pattern ∧ start ≤ entry.1 ∧ entry.1 ≤ stop)
    (ordered : pairs.Pairwise (fun left right => left.1 < right.1)) :
    pairs = selected pattern (window array start stop) :=
  Proofs.Servers.Redis.Data.Arrays.Grep.selected_unique_ascending hv h pattern members ordered

/-- For `stop < start`, the only strictly descending such list over `[stop, start]`. -/
theorem selected_unique_descending {array : SparseArray} {start stop : Nat} (hv : Valid array)
    (h : stop < start) (pattern : Bytes) {pairs : List (Nat × Bytes)}
    (members : ∀ entry, entry ∈ pairs ↔
      entry ∈ array.entries ∧ entry.2 = pattern ∧ stop ≤ entry.1 ∧ entry.1 ≤ start)
    (ordered : pairs.Pairwise (fun left right => right.1 < left.1)) :
    pairs = selected pattern (window array start stop) :=
  Proofs.Servers.Redis.Data.Arrays.Grep.selected_unique_descending hv h pattern members ordered

/-! ## Reply shape -/

theorem hitReply_false (entry : Nat × Bytes) : hitReply false entry = .integer entry.1 := rfl

theorem hitReply_true (entry : Nat × Bytes) : hitReply true entry = pairReply entry := rfl

/-- With WITHVALUES every returned value is the pattern itself. -/
theorem selected_map_hitReply_true (pattern : Bytes) (pairs : List (Nat × Bytes)) :
    (selected pattern pairs).map (hitReply true) =
      (selected pattern pairs).map fun entry => .array [.integer entry.1, .bulk pattern] :=
  Proofs.Servers.Redis.Data.Arrays.Grep.selected_map_hitReply_true pattern pairs

/-- Without LIMIT, the WITHVALUES reply is a sublist of ARSCAN's on the same endpoints: the
same pairs, in the same order, with the non-matching ones left out. -/
theorem grep_withValues_sublist_scan {store : Store} {key : Key} {start stop : Int}
    {pattern : Bytes} {items hits : List Reply}
    (hs : scan store key start stop none = .ok (.array items))
    (hg : grep store key start stop pattern true none = .ok (.array hits)) :
    hits.Sublist items :=
  Proofs.Servers.Redis.Data.Arrays.Grep.grep_withValues_sublist_scan hs hg

/-! ## LIMIT -/

/-- A valid LIMIT keeps the first `count` matches of the reply without LIMIT, and leaves every
error unchanged. The match comes first: LIMIT counts matches, not visited slots. -/
theorem grep_limit (store : Store) (key : Key) (start stop : Int) (pattern : Bytes)
    (withValues : Bool) {count : Int} (pos : 0 < count) (fits : count < 2 ^ 63) :
    grep store key start stop pattern withValues (some count) =
      match grep store key start stop pattern withValues none with
      | .ok (.array hits) => .ok (.array (hits.take count.toNat))
      | other => other :=
  Proofs.Servers.Redis.Data.Arrays.Grep.grep_limit store key start stop pattern withValues
    pos fits

end Grep

end Silmaril.Servers.Redis.Data.Arrays

end
