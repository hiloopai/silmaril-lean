module

public import Silmaril.Machine.SQLite.Spec.Vfs.Defs

public section

namespace Silmaril.Proofs.Machine.SQLite.Spec.Vfs

open Silmaril.Machine.SQLite.Spec.Vfs
open Silmaril.Machine.SqliteVfs

variable {N : Type} [DecidableEq N]

/-! ## Store-level roundtrip

A write followed by a read at the same (name, path) returns the written data
and preserves the store for other keys. These are the primitive building blocks;
the fold example applies them through `Free.fold`. -/

/-- `Store.set s n p v` returns `v` at `(n, p)`. -/
theorem Store.set_self
    (s : Store N) (name : N) (path : String) (v : Option Bytes) :
    (s.set name path v) name path = v := by
  simp [Store.set]

/-- `Store.set` preserves other keys. -/
theorem Store.set_other
    (s : Store N) (name : N) (path : String) (v : Option Bytes)
    (n : N) (p : String) (hne : ¬(n = name ∧ p = path)) :
    (s.set name path v) n p = s n p := by
  simp [Store.set, hne]

/-- Write via storeStep succeeds on a present file. -/
theorem storeStep_write_present
    (name : N) (path : String) (offset : Nat) (data : Bytes)
    (s : Store N) (file : Bytes) (h : s name path = some file) :
    storeStep s (.write name path offset data) =
      (.ok (), s.set name path (some (writeFile file offset data))) := by
  simp [storeStep, h]

/-- Read via storeStep on a present file. -/
theorem storeStep_read_present
    (name : N) (path : String) (offset count : Nat)
    (s : Store N) (file : Bytes) (h : s name path = some file) :
    storeStep s (.read name path offset count) =
      (readFile file offset count, s) := by
  simp [storeStep, h]; rfl

/-- A write-then-read roundtrip: writing data at offset 0 and reading it back
    from the updated store yields the read result of the overwritten file.
    This is the store-level building block used by the `writeRead` fold example. -/
theorem write_read_roundtrip
    (name : N) (path : String) (data : Bytes)
    (s : Store N) (file : Bytes) (h : s name path = some file) :
    let s' := (storeStep s (.write name path 0 data)).2
    storeStep s' (.read name path 0 data.length) =
      (readFile (writeFile file 0 data) 0 data.length, s') := by
  simp only [storeStep, h, Store.set_self]; rfl

end Silmaril.Proofs.Machine.SQLite.Spec.Vfs
