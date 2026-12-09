module

public import Silmaril.Wasm.Wax.Full.Compile.Target.Types.Defs

@[expose] public section

/-! # Wax full target validation: memory and table limits

Validity of `Target.Limits` for a memory and for a table, covering the three proposals that
extend Core limits: memory64 (`i64` address type), custom page sizes (`pageSizeLog2`) and
threads (`shared`). Transcribed from `limits`, `max_memory_size` and `max_table_size` in
`src/lib-wasm/validation.ml` of ocsigen/wax `v0.3.0` (commit
`a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`).

* A memory's page size is 2^0 or 2^16 bytes (custom page sizes allows exactly 1 and 65536).
* A shared memory declares a maximum.
* `min ≤ max` and both are at most `maxMemoryPages`: `min(2^bits - 1, 2^(bits - p))` for
  `bits` the address width and `2^p` the page size. The `2^(bits - p)` term bounds the
  addressable bytes and `2^bits - 1` bounds a page index; with the default page size this
  is 65536 pages (`i32`) or 2^48 pages (`i64`).
* A table's size is at most `2^bits - 1`.

One deliberate difference: upstream accepts a page size or `shared` flag on table limits
when it can parse them (its text parser never produces them). No proposal Wax targets
gives tables either, so here `TableLimitsOk` rejects both.

`MemLimitsOk` and `TableLimitsOk` are the judgements; `checkMemLimits` and
`checkTableLimits` decide them (`Thms`: `checkMemLimits_ok_iff`, `checkTableLimits_ok_iff`).
The checkers stop at the first violated rule, while upstream reports all of them.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- The width in bits of an address. -/
def addrBits : AddressType → Nat
  | .i32 => 32
  | .i64 => 64

/-- The base-2 logarithm of the page size: 16 unless a custom page size is given. -/
def pageLog2 (l : Limits) : Nat := l.pageSizeLog2.getD 16

/-- `max_memory_size`: the largest number of pages a memory may declare. -/
def maxMemoryPages (a : AddressType) (p : Nat) : Nat :=
  min (2 ^ addrBits a - 1) (if addrBits a ≤ p then 0 else 2 ^ (addrBits a - p))

/-- `max_table_size`: the largest number of elements a table may declare. -/
def maxTableSize (a : AddressType) : Nat := 2 ^ addrBits a - 1

/-- `min ≤ max` and both bounded by `bound`. -/
structure BoundedBy (bound : Nat) (l : Limits) : Prop where
  min_le : l.min ≤ bound
  max_ok : ∀ m, l.max = some m → l.min ≤ m ∧ m ≤ bound

/-- Valid limits of a memory. -/
structure MemLimitsOk (l : Limits) : Prop where
  pageSize : l.pageSizeLog2 = none ∨ l.pageSizeLog2 = some 0 ∨ l.pageSizeLog2 = some 16
  sharedMax : l.shared = true → l.max.isSome = true
  bounded : BoundedBy (maxMemoryPages l.addressType (pageLog2 l)) l

/-- Valid limits of a table. -/
structure TableLimitsOk (l : Limits) : Prop where
  noPageSize : l.pageSizeLog2 = none
  notShared : l.shared = false
  bounded : BoundedBy (maxTableSize l.addressType) l

/-- Why limits are invalid. -/
inductive LimitsError where
  /-- A memory page size other than 1 or 65536. -/
  | invalidPageSize
  /-- A page size on a table. -/
  | tablePageSize
  /-- A shared table. -/
  | sharedTable
  /-- A shared memory without a maximum. -/
  | sharedWithoutMax
  /-- `min > max`. -/
  | minAboveMax
  /-- A bound above the largest allowed size. -/
  | tooLarge (bound : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Check `BoundedBy bound l`. -/
def checkBounds (bound : Nat) (l : Limits) : Except LimitsError Unit :=
  match l.max with
  | none => if l.min ≤ bound then .ok () else .error (.tooLarge bound)
  | some m =>
    if l.min ≤ m then (if m ≤ bound then .ok () else .error (.tooLarge bound))
    else .error .minAboveMax

/-- Check `MemLimitsOk`. -/
def checkMemLimits (l : Limits) : Except LimitsError Unit :=
  if !(l.pageSizeLog2 == none || l.pageSizeLog2 == some 0 || l.pageSizeLog2 == some 16) then
    .error .invalidPageSize
  else if l.shared && l.max.isNone then .error .sharedWithoutMax
  else checkBounds (maxMemoryPages l.addressType (pageLog2 l)) l

/-- Check `TableLimitsOk`. -/
def checkTableLimits (l : Limits) : Except LimitsError Unit :=
  if l.pageSizeLog2.isSome then .error .tablePageSize
  else if l.shared then .error .sharedTable
  else checkBounds (maxTableSize l.addressType) l

end Silmaril.Wasm.Wax.Full.Validate
