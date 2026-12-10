module

import Silmaril.Servers.Redis.Data.Arrays.Grep.Thms

/-! Kernel-checked examples for `ARGREP key start end EXACT pattern [WITHVALUES] [LIMIT count]`. -/

namespace Silmaril.Servers.Redis.Data.Arrays.Grep

open Scan (pairReply)

private def key : Key := [0, 255]
private def other : Key := [7]
private def top : Nat := 18446744073709551614
private def empty : Store := Store.empty
private def strings : Store := empty.setString key [97]
/-- Holes at 0, 5 and 10 to 2^63 - 1. `a` at 1, 6 and 2^63; `A` at 2; `a NUL` at 3; empty bytes
at 4; `1`, `01` and `1.0` at 7, 8 and 9. -/
private def entries : List (Nat × Bytes) :=
  [(1, [97]), (2, [65]), (3, [97, 0]), (4, []), (6, [97]), (7, [49]), (8, [48, 49]),
    (9, [49, 46, 48]), (2 ^ 63, [97])]
private def sparse : Store := (empty.write key (some (.array ⟨entries⟩))).setString other [97]
private def indices (items : List Nat) : Response := .ok (.array (items.map (.integer ·)))
private def pairs (items : List (Nat × Bytes)) : Response := .ok (.array (items.map pairReply))
private def argrep (start stop : Int) (pattern : Bytes) (withValues : Bool := false)
    (limit : Option Int := none) : Command :=
  .argrep key start stop pattern withValues limit

-- Byte equality: case, a trailing NUL and numeric spelling all distinguish.
example : step sparse (argrep 0 top [97]) = (indices [1, 6, 2 ^ 63], sparse) := rfl
example : step sparse (argrep 0 top [65]) = (indices [2], sparse) := rfl
example : step sparse (argrep 0 top [97, 0]) = (indices [3], sparse) := rfl
example : step sparse (argrep 0 top [49]) = (indices [7], sparse) := rfl
example : step sparse (argrep 0 top [48, 49]) = (indices [8], sparse) := rfl
example : step sparse (argrep 0 top [49, 46, 48]) = (indices [9], sparse) := rfl
example : step sparse (argrep 0 top [98]) = (indices [], sparse) := rfl
-- The empty pattern matches occupied empty bytes, never a hole.
example : step sparse (argrep 0 top []) = (indices [4], sparse) := rfl
example : step sparse (argrep 5 5 []) = (indices [], sparse) := rfl

-- Direction and inclusive endpoints, as ARSCAN.
example : step sparse (argrep top 0 [97]) = (indices [2 ^ 63, 6, 1], sparse) := rfl
example : step sparse (argrep 6 1 [97]) = (indices [6, 1], sparse) := rfl
example : step sparse (argrep 2 5 [97]) = (indices [], sparse) := rfl
example : step sparse (argrep 6 6 [97]) = (indices [6], sparse) := rfl

-- WITHVALUES: nested `[index, value]` pairs, the value being the pattern.
example : step sparse (argrep 0 top [97] true) =
    (pairs [(1, [97]), (6, [97]), (2 ^ 63, [97])], sparse) := rfl
example : step sparse (argrep top 0 [] true) = (pairs [(4, [])], sparse) := rfl

-- LIMIT counts matches after the filter: the first slot in range, `A` at 2, does not use it up.
example : step sparse (argrep 2 top [97] false (some 1)) = (indices [6], sparse) := rfl
example : step sparse (argrep top 0 [97] false (some 2)) = (indices [2 ^ 63, 6], sparse) := rfl
example : step sparse (argrep top 0 [97] true (some 1)) = (pairs [(2 ^ 63, [97])], sparse) := rfl
example : step sparse (argrep 0 top [97] true (some 9223372036854775807)) =
    (pairs [(1, [97]), (6, [97]), (2 ^ 63, [97])], sparse) := rfl

-- Order: start, end, LIMIT, then WRONGTYPE, then a missing key: ARSCAN's checks.
example : step strings (argrep (-1) (-1) [97] true (some 0)) =
    (.error (.base .invalidIndex), strings) := rfl
example : step empty (argrep 0 (top + 1) [97] false (some 0)) =
    (.error (.base .invalidIndex), empty) := rfl
example : step strings (argrep 0 0 [97] false (some 0)) = (.error .limitNotPositive, strings) :=
  rfl
example : step strings (argrep 0 0 [97] false (some (2 ^ 63))) =
    (.error .invalidInteger, strings) := rfl
example : step empty (argrep 0 0 [97] false (some (-(2 ^ 63) - 1))) =
    (.error .invalidInteger, empty) := rfl
example : step strings (argrep 0 0 [97] true) = (.error (.base .wrongType), strings) := rfl
example : step empty (argrep 0 top [97] true (some 1)) = (indices [], empty) := rfl
example : step sparse (.argrep other 0 0 [97] false none) =
    (.error (.base .wrongType), sparse) := rfl
-- The signed underflow fallback of the index conversion.
example : step sparse (argrep (-18446744073709551614) 0 [97]) = (indices [1], sparse) := rfl
example : step sparse (argrep (-18446744073709551609) 0 [97]) = (indices [6, 1], sparse) := rfl

-- Earlier forms are unchanged.
example : step sparse (.base (.base (.arcount key))) = (.ok (.integer 9), sparse) := rfl
example : step sparse (.base (.arscan key 1 3 none)) =
    (pairs [(1, [97]), (2, [65]), (3, [97, 0])], sparse) := rfl
example : step strings (.base (.base (.arget key 0))) = (.error (.base .wrongType), strings) :=
  rfl

-- The central header theorems use only the standard axioms.
/--
info: 'Silmaril.Servers.Redis.Data.Arrays.Grep.error_preserves_store' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms error_preserves_store
/--
info: 'Silmaril.Servers.Redis.Data.Arrays.Grep.grep_ok_args' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grep_ok_args
/--
info: 'Silmaril.Servers.Redis.Data.Arrays.Grep.grep_error_iff_scan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grep_error_iff_scan
/--
info: 'Silmaril.Servers.Redis.Data.Arrays.Grep.mem_selected_window_iff_readSlot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mem_selected_window_iff_readSlot
/--
info: 'Silmaril.Servers.Redis.Data.Arrays.Grep.selected_unique_ascending' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms selected_unique_ascending
/--
info: 'Silmaril.Servers.Redis.Data.Arrays.Grep.selected_unique_descending' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms selected_unique_descending
/--
info: 'Silmaril.Servers.Redis.Data.Arrays.Grep.grep_withValues_sublist_scan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grep_withValues_sublist_scan
/--
info: 'Silmaril.Servers.Redis.Data.Arrays.Grep.grep_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grep_limit

end Silmaril.Servers.Redis.Data.Arrays.Grep
