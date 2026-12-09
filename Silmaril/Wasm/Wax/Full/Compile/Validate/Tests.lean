module

import Silmaril.Wasm.Wax.Full.Compile.Validate.Features.Defs
import Silmaril.Wasm.Wax.Full.Compile.Validate.Limits.Defs
import Silmaril.Wasm.Wax.Full.Compile.Validate.Types.Defs
import Silmaril.Wasm.Wax.Full.Compile.Validate.Instr.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Validate.Features.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Validate.Limits.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Validate.Types.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Validate.Instr.Defs

/-! # Fixtures for the Wax full target validator

Positive and negative cases for each rule. By the `Thms` modules, a checker's answer on a
fixture is the judgement's answer.

The sources:

* `fam`: the context of `tests/wax-full/encode/families.wat`, whose module the reference
  compiler (`wax` v0.3.0, `--validate`) and `wasm-tools validate --features all` accept.
  Its type indices: `$ft` 0, `$ct` 1, `$pt` 2, `$arr` 3, `$obj` 4, `$vt` 5. Its tags'
  function types are put at 6 (`$yield`) and 7 (`$exn`).
* `spec:<file>:<line>`: a module of the WebAssembly proposal test suites, as vendored by
  ocsigen/wax `v0.3.0` (commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`) under
  `test/wasm-test-suite/core/`. Each such fixture is the rule the module tests, transcribed
  to the binary target.
-/

namespace Silmaril.Wasm.Wax.Full.Validate.Tests

meta section

open Target

def fn (ps rs : List BValType) : BSubType :=
  { typ := .func ⟨(ps.map (none, ·)).toArray, rs.toArray⟩, supertype := none, final := true }
def ct (y : Nat) : BSubType := { typ := .cont y, supertype := none, final := true }
def st (fs : List BValType) : BSubType :=
  { typ := .struct (fs.map fun t => (none, ⟨false, .value t⟩)).toArray, supertype := none,
    final := true }
def rf (null : Bool) (x : Nat) : BValType := .ref ⟨null, .type x⟩
def m (offset align : Nat) : MemArg := ⟨offset, align⟩

/-! ## The `families.wat` context -/

def famTypes : Array BSubType :=
  #[fn [.i32] [.i32], ct 0, st [.i32, .i32], st [.i64],
    { st [.i32] with descriptor := some 5 }, { st [rf false 0] with describes := some 4 },
    fn [.i32] [.i32], fn [.i32] []]

def fam : Ctx :=
  { types := famTypes, tags := #[6, 7],
    memories := #[{ min := 1, max := some 2, shared := true },
                  { min := 1, max := none, addressType := .i64 }] }

/-! ## Wide arithmetic -/

#guard check fam .add128 == .ok ([.i64, .i64, .i64, .i64], [.i64, .i64])
#guard check fam .sub128 == .ok ([.i64, .i64, .i64, .i64], [.i64, .i64])
#guard check fam (.mulWide .signed) == .ok ([.i64, .i64], [.i64, .i64])
-- spec:wide-arithmetic.wast:400: `i64.add128` does not have type `[i64 i64 i64 i64] → [i64]`.
#guard check fam .add128 != .ok ([.i64, .i64, .i64, .i64], [.i64])

/-! ## Threads -/

-- fam `$atomics`: each access as the reference compiler accepts it.
#guard check fam (.atomic 0 (.rmw .add .i32 none) (m 0 4)) == .ok ([.i32, .i32], [.i32])
#guard check fam (.atomic 0 (.rmw .cmpxchg .i64 (some .w16)) (m 8 2)) ==
  .ok ([.i32, .i64, .i64], [.i64])
#guard check fam (.atomic 0 (.store .i32 (some .w8)) (m 0 1)) == .ok ([.i32, .i32], [])
#guard check fam .atomicFence == .ok ([], [])
#guard check fam (.atomic 0 .notify (m 0 4)) == .ok ([.i32, .i32], [.i32])
#guard check fam (.atomic 0 (.wait .i32) (m 0 4)) == .ok ([.i32, .i32, .i64], [.i32])
#guard check fam (.atomic 0 (.wait .i64) (m 0 8)) == .ok ([.i32, .i64, .i64], [.i32])
-- The address operand follows the memory's address type (memory64).
#guard check fam (.atomic 1 (.load .i64 none) (m 0 8)) == .ok ([.i64], [.i64])
-- spec:threads/atomic.wast:442,451,460: alignment below the access width.
#guard check fam (.atomic 0 (.load .i32 none) (m 0 1)) == .invalid
#guard check fam (.atomic 0 (.load .i64 none) (m 0 1)) == .invalid
#guard check fam (.atomic 0 (.load .i32 (some .w16)) (m 0 1)) == .invalid
-- Alignment above the access width is invalid too (exactly natural, not at most).
#guard check fam (.atomic 0 (.load .i32 none) (m 0 8)) == .invalid
-- `i32.atomic.load32_u` does not exist.
#guard check fam (.atomic 0 (.load .i32 (some .w32)) (m 0 4)) == .invalid
-- Unknown memory.
#guard check fam (.atomic 2 (.load .i32 none) (m 0 4)) == .invalid
-- An offset of 2^32 does not fit a 32-bit memory but does fit a 64-bit one.
#guard check fam (.atomic 0 (.load .i32 none) (m (2 ^ 32) 4)) == .invalid
#guard check fam (.atomic 1 (.load .i32 none) (m (2 ^ 32) 4)) == .ok ([.i64], [.i32])

/-! ## Stack switching -/

-- fam `$switching`, inside `block $h (result i32 (ref $ct))`.
def famH : Ctx := { fam with labels := [[.i32, rf false 1]] }

#guard check famH (.resume 1 [.onLabel 0 0]) == .ok ([.i32, rf true 1], [.i32])
#guard check fam (.contNew 1) == .ok ([rf true 0], [rf false 1])
#guard check { fam with exactAlloc := true } (.contNew 1) ==
  .ok ([rf true 0], [.ref ⟨false, .exact 1⟩])
#guard check fam (.suspend 0) == .ok ([.i32], [.i32])
#guard check fam (.resumeThrowRef 1 []) == .ok ([.ref ⟨true, .exn⟩, rf true 1], [.i32])
#guard check fam (.resumeThrow 1 1 []) == .ok ([.i32, rf true 1], [.i32])
-- `cont.new` of a type that is not a continuation type.
#guard check fam (.contNew 0) == .invalid
-- The handler label must receive the tag's parameters and a continuation.
#guard check fam (.resume 1 [.onLabel 0 0]) == .invalid
#guard check { fam with labels := [[.i32]] } (.resume 1 [.onLabel 0 0]) == .invalid
#guard check { fam with labels := [[.i64, rf false 1]] } (.resume 1 [.onLabel 0 0]) == .invalid
#guard check { fam with labels := [[.i32, rf false 0]] } (.resume 1 [.onLabel 0 0]) == .invalid

/-- spec:stack-switching/validation.wast:244-341: `$ft0` 0, `$ct0` 1, `$ft1` 2, `$ct1` 3,
`$ft2` 4, `$ct2` 5, then `$ft1_alt` 6, `$ct1_alt` 7 with the parameter or the result
changed to `i64`. -/
def bindTypes (alt : BSubType) : Array BSubType :=
  #[fn [] [.i32], ct 0, fn [.i32] [.i32], ct 2, fn [.i64, .i32] [.i32], ct 4, alt, ct 6]

def bindCtx (alt : BSubType) : Ctx := { types := bindTypes alt }

-- Binding one argument of `$ct2` gives `$ct1`.
#guard check (bindCtx (fn [] [])) (.contBind 5 3) == .ok ([.i64, rf true 5], [rf false 3])
-- Binding nothing.
#guard check (bindCtx (fn [] [])) (.contBind 3 3) == .ok ([rf true 3], [rf false 3])
-- validation.wast:265: the two continuation types disagree on parameters.
#guard check (bindCtx (fn [.i64] [.i32])) (.contBind 5 7) == .invalid
-- validation.wast:293: the two continuation types disagree on results.
#guard check (bindCtx (fn [.i32] [.i64])) (.contBind 5 7) == .invalid
-- validation.wast:321: going from 0 to 1 arguments.
#guard check (bindCtx (fn [] [])) (.contBind 1 3) == .invalid
-- validation.wast:223: `cont.bind` on a function type.
#guard check (bindCtx (fn [] [])) (.contBind 0 0) == .invalid

/-- `switch`: `(rec (type $fs (func (param (ref null $cs)))) (type $cs (cont $fs)))`, a
tag `$sw` of type `[] → []` and a tag `$bad` of type `[i32] → []`. -/
def swCtx : Ctx :=
  { types := #[fn [rf true 1] [], ct 0, fn [] [], fn [.i32] []], tags := #[2, 3] }

#guard check swCtx (.switch 1 0) == .ok ([rf true 1], [rf true 1])
#guard check swCtx (.switch 1 1) == .invalid
#guard check swCtx (.resume 1 [.onSwitch 0]) == .ok ([rf true 1, rf true 1], [])
#guard check swCtx (.resume 1 [.onSwitch 1]) == .invalid
-- The last parameter of a `switch` continuation must be a continuation.
#guard check fam (.switch 1 0) == .invalid

/-! ## Out of scope -/

#guard check fam .nop == .outOfScope
#guard check fam (.call 0) == .outOfScope
#guard check fam (.hinted {} .add128) == .outOfScope

/-! ## Limits -/

def mem (mn : Nat) (mx : Option Nat := none) (a : AddressType := .i32) (p : Option Nat := none)
    (s : Bool := false) : Limits := ⟨mn, mx, a, p, s⟩

/-- The error a limits check reports, if any. -/
def err (e : Except LimitsError Unit) : Option LimitsError :=
  match e with
  | .ok _ => none
  | .error e => some e

-- fam `$m` and `$m64`.
#guard err (checkMemLimits (mem 1 (some 2) (s := true))) == none
#guard err (checkMemLimits (mem 1 (a := .i64))) == none
-- spec:custom-page-sizes/custom-page-sizes-invalid.wast:13-78.
#guard [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17].all fun p =>
  err (checkMemLimits (mem 0 (p := some p))) == some .invalidPageSize
#guard err (checkMemLimits (mem 0 (p := some 0))) == none
#guard err (checkMemLimits (mem 0 (p := some 16))) == none
-- spec:custom-page-sizes/memory_max.wast:5,14,23,29.
#guard err (checkMemLimits (mem 0xFFFF_FFFF (p := some 0))) == none
#guard err (checkMemLimits (mem 65536 (p := some 16))) == none
#guard err (checkMemLimits (mem 0x1_0000_0000 (p := some 0))) == some (.tooLarge 0xFFFF_FFFF)
#guard err (checkMemLimits (mem 65537 (p := some 16))) == some (.tooLarge 65536)
-- spec:custom-page-sizes/memory_max_i64.wast:6,15,32.
#guard err (checkMemLimits (mem 0xFFFF_FFFF_FFFF_FFFF (a := .i64) (p := some 0))) == none
#guard err (checkMemLimits (mem 0x1_0000_0000_0000 (a := .i64) (p := some 16))) == none
#guard err (checkMemLimits (mem 0x1_0000_0000_0001 (a := .i64) (p := some 16))) ==
  some (.tooLarge (2 ^ 48))
-- A shared memory needs a maximum.
#guard err (checkMemLimits (mem 1 (s := true))) == some .sharedWithoutMax
#guard err (checkMemLimits (mem 2 (some 1))) == some .minAboveMax
-- Tables: no page size, never shared, at most 2^32 - 1 (or 2^64 - 1) elements.
#guard err (checkTableLimits (mem 1)) == none
#guard err (checkTableLimits (mem 0xFFFF_FFFF)) == none
#guard err (checkTableLimits (mem 0x1_0000_0000)) == some (.tooLarge 0xFFFF_FFFF)
#guard err (checkTableLimits (mem 0x1_0000_0000 (a := .i64))) == none
#guard err (checkTableLimits (mem 1 (p := some 16))) == some .tablePageSize
#guard err (checkTableLimits (mem 1 (some 1) (s := true))) == some .sharedTable

/-! ## Descriptor clauses -/

def sd (d : Option Nat := none) (b : Option Nat := none) (fin := true) : BSubType :=
  { st [] with descriptor := d, describes := b, final := fin }
def fd (d : Option Nat := none) (b : Option Nat := none) : BSubType :=
  { fn [] [] with descriptor := d, describes := b }
def ad (d : Option Nat := none) (b : Option Nat := none) : BSubType :=
  { typ := .array ⟨false, .packed .i8⟩, supertype := none, final := true, descriptor := d,
    describes := b }

-- fam: the rec group `($obj, $vt)` at index 4.
#guard checkRecGroupDescriptors 4 #[famTypes[4]!, famTypes[5]!]
-- spec:custom-descriptors/descriptors.wast:72-116: a clause outside its rec group.
#guard !checkRecGroupDescriptors 0 #[sd (d := some 1)]
#guard !checkRecGroupDescriptors 0 #[sd (b := some 1)]
#guard !checkRecGroupDescriptors 1 #[sd (d := some 0)]
#guard !checkRecGroupDescriptors 1 #[sd (b := some 0)]
-- descriptors.wast:118,128: not reciprocal.
#guard !checkRecGroupDescriptors 0 #[sd (d := some 1), sd]
#guard !checkRecGroupDescriptors 0 #[sd, sd (b := some 0)]
-- descriptors.wast:138,148: forward use of the described type.
#guard !checkRecGroupDescriptors 0 #[sd (b := some 1), sd (d := some 0)]
#guard !checkRecGroupDescriptors 0 #[sd (d := some 0) (b := some 0)]
-- descriptors.wast:163-220: both types must be structs.
#guard !checkRecGroupDescriptors 0 #[fd (d := some 1), sd (b := some 0)]
#guard !checkRecGroupDescriptors 0 #[sd (d := some 1), fd (b := some 0)]
#guard !checkRecGroupDescriptors 0 #[ad (d := some 1), sd (b := some 0)]
#guard !checkRecGroupDescriptors 0 #[sd (d := some 1), ad (b := some 0)]
-- The positive form of those modules, and a finality mismatch.
#guard checkRecGroupDescriptors 0 #[sd (d := some 1), sd (b := some 0)]
#guard !checkRecGroupDescriptors 0 #[sd (d := some 1), sd (b := some 0) (fin := false)]

/-! ## Continuation type definitions, supertypes, heap types -/

#guard checkContDef famTypes famTypes[1]!
#guard !checkContDef famTypes (ct 2)
#guard !checkContDef famTypes (ct 1)
#guard !checkContDef famTypes (ct 99)

def hsubRefl (a b : Nat) : Bool := a == b

def openSd (d : Option Nat := none) : BSubType := { sd (d := d) with final := false }

#guard checkSuperExt #[openSd (some 1)] hsubRefl { sd (some 1) with supertype := some 0 }
-- The supertype has a descriptor and the subtype does not, or the reverse.
#guard !checkSuperExt #[openSd (some 1)] hsubRefl { sd with supertype := some 0 }
#guard !checkSuperExt #[openSd] hsubRefl { sd (some 1) with supertype := some 0 }
-- A final supertype.
#guard !checkSuperExt #[sd] hsubRefl { sd with supertype := some 0 }
-- `cont` extends only `cont`, with a function subtype.
#guard checkSuperExt #[{ ct 5 with final := false }] hsubRefl { ct 5 with supertype := some 0 }
#guard !checkSuperExt #[{ ct 5 with final := false }] hsubRefl { ct 6 with supertype := some 0 }
#guard !checkSuperExt #[openSd] hsubRefl { ct 5 with supertype := some 0 }

#guard checkHeapType famTypes (.exact 5)
#guard !checkHeapType famTypes (.exact 8)
#guard checkHeapType famTypes .noCont

/-! ## Proposal gating (over the shared `Target.Proposal`) -/

-- fam `$descriptors` uses custom descriptors; upstream rejects it unless enabled.
def descriptorsBody : List BInstr :=
  [.localGet 0, .structNewDesc 4, .refGetDesc 4, .drop, .refNull .none, .localGet 0,
   .refCastDescEq ⟨true, .type 4⟩]

#guard (exprProposals descriptorsBody).contains .customDescriptors
#guard !admits (Proposal.upstream false) (exprProposals descriptorsBody)
#guard admits (Proposal.upstream true) (exprProposals descriptorsBody)
#guard firstDisabled? (Proposal.upstream false) (exprProposals descriptorsBody) ==
  some .customDescriptors
#guard admits (Proposal.upstream false) (exprProposals [.add128, .atomicFence, .contNew 1])

end

end Silmaril.Wasm.Wax.Full.Validate.Tests
