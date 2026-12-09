module

import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Binary.ModuleTests
meta import Silmaril.Wasm.Wax.Full.Compile.Binary.Encode.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Validate.Check.Defs

/-! # Whole-module fixtures for the Wax full target validator

Mixed modules, where Core instructions and extension instructions share bodies, checked
by `checkModule`:

* `Binary.ModuleTests.payload` is the payload of `tests/wax-full/encode/module.wat`. The
  reference compiler (`wax` v0.3.0 with `-X custom-descriptors --validate`) and
  `wasm-tools` 1.264.0 `validate --features all` both accept it.
* `fam` is `tests/wax-full/encode/families.wat` as a module. The function bodies are those
  of T1's golden tests (`Binary/Tests.lean`), which match the reference compiler's bytes.
  The reference compiler adds `(elem declare func $id)` for `ref.func $id`
  (`declare_refs.ml`), and so does `fam`. Type indices: `$ft` 0, `$ct` 1, `$pt` 2,
  `$arr` 3, `$obj` 4, `$vt` 5. Then come the tag types (6, 7), the function types
  (8–12, 14) and the block type `[] → [i32 (ref $ct)]` (13).

Each negative variant changes one thing, and the comment says what.
-/

namespace Silmaril.Wasm.Wax.Full.Validate.ModuleTests

meta section

open Target

def fnT (ps rs : List BValType) : BRecType :=
  #[(none, { typ := .func ⟨(ps.map (none, ·)).toArray, rs.toArray⟩, supertype := none,
             final := true })]
def rf (null : Bool) (h : HeapType Nat) : BValType := .ref ⟨null, h⟩
def i32c (i : Int) : BInstr := .const (.i32 (UInt32.ofInt i))
def i64c (i : Int) : BInstr := .const (.i64 (UInt64.ofInt i))
def f32c (bits : UInt32) : BInstr := .const (.f32 bits)
def lg (x : Nat) : BInstr := .localGet x
def m (offset align : Nat) : MemArg := ⟨offset, align⟩
def v128 (l : List Nat) : ByteArray := ⟨(l.map Nat.toUInt8).toArray⟩
def le32 (l : List Nat) : List Nat :=
  l.flatMap fun n => [n % 256, n / 256 % 256, n / 65536 % 256, n / 16777216]
def fld (mu : Bool) (t : BStorageType) : Option String × BFieldType := (none, ⟨mu, t⟩)

def isOk : ModVerdict → Bool | .ok => true | _ => false
def isInvalid : ModVerdict → Bool | .invalid _ => true | _ => false

/-! ## The reference module -/

#guard isOk (checkModule Binary.ModuleTests.payload)
-- It has an exact function import, so it needs custom descriptors.
#guard isInvalid (checkModule Binary.ModuleTests.payload (cd := false))

-- As an emission check: the fixture is emitted; a variant with a misaligned atomic
-- in `$init` is not.
#guard (Full.emit [.structural, .validate] Binary.ModuleTests.fixture).toBool
def badInit : Output :=
  { Binary.ModuleTests.fixture with
    payload := { Binary.ModuleTests.payload with
      code := Binary.ModuleTests.payload.code.set 1
        ⟨[], [i32c 0, .atomic 1 (.load .i32 none) ⟨0, 2⟩, .drop]⟩ } }
#guard !(Full.emit [.structural, .validate] badInit).toBool

/-! ## `families.wat` -/

def famTypes : List BRecType :=
  [#[(none, { typ := .func ⟨#[(none, .i32)], #[.i32]⟩, supertype := none, final := true }),
     (none, { typ := .cont 0, supertype := none, final := true })],
   #[(none, { typ := .struct #[fld true (.value .i32), fld false (.packed .i8)],
              supertype := none, final := true })],
   #[(none, { typ := .array ⟨true, .value .i64⟩, supertype := none, final := true })],
   #[(none, { typ := .struct #[fld false (.value .i32)], supertype := none, final := true,
              descriptor := some 5 }),
     (none, { typ := .struct #[fld false (.value (rf false (.type 0)))], supertype := none,
              final := true, describes := some 4 })],
   fnT [.i32] [.i32], fnT [.i32] [],
   fnT [rf false (.type 1)] [.i32], fnT [.i64, .i64, .i64, .i64] [.i64, .i64],
   fnT [rf false (.exact 5)] [rf true (.type 4)], fnT [rf true (.type 3), rf true .any] [.i32],
   fnT [] [.i32], fnT [] [.i32, rf false (.type 1)], fnT [.i32] [.f64]]

def switching : List BInstr :=
  [.block () (some (.typeUse 13))
      [i32c 7, lg 0, .resume 1 [.onLabel 0 0], .return],
   .drop, .drop, .refFunc 0, .contNew 1, .drop, i32c 1, .suspend 0]

def wide : List BInstr :=
  [lg 0, lg 1, lg 2, lg 3, .add128, lg 2, lg 3, .sub128, .drop, .drop,
   lg 0, lg 1, .mulWide .signed, .drop, .drop, lg 0, lg 1, .mulWide .unsigned]

def atomics : List BInstr :=
  [lg 0, i32c 1, .atomic 0 (.rmw .add .i32 none) (m 0 4), .drop,
   lg 0, i64c 1, i64c 2, .atomic 0 (.rmw .cmpxchg .i64 (some .w16)) (m 8 2), .drop,
   lg 0, i32c 3, .atomic 0 (.store .i32 (some .w8)) (m 0 1),
   .atomicFence,
   lg 0, i32c 1, .atomic 0 .notify (m 0 4), .drop,
   lg 0, i32c 0, i64c (-1), .atomic 0 (.wait .i32) (m 0 4)]

def descriptors : List BInstr :=
  [i32c 1, lg 0, .structNewDesc 4, .refGetDesc 4, .drop,
   .refNull .none, lg 0, .refCastDescEq ⟨true, .type 4⟩]

def gc : List BInstr :=
  [i32c 1, i32c 2, .structNew 2, .structGet (some .signed) 2 1, .drop,
   lg 0, i32c 0, i64c (-5), .arraySet 3,
   i64c 1, i64c 2, .arrayNewFixed 3 2, .drop,
   .block () (some (.valType (rf false .i31)))
     [lg 1, .brOnCast 0 ⟨true, .any⟩ ⟨false, .i31⟩, .drop, i32c 0, .refI31],
   .drop, lg 1, .refCast ⟨false, .i31⟩, .i31Get .unsigned]

def exceptions : List BInstr :=
  [.block () (some (.valType .i32))
     [.tryTable () none [.catch 1 0] [i32c 4, .throw 1], .unreachable],
   .try () (some (.valType .i32)) [i32c 1] [(1, [])] (some [i32c 2]),
   .binOp (.i32 .add)]

def simd : List BInstr :=
  [.vecConst (v128 (le32 [1, 2, 3, 4])),
   i64c 0, .vecLoad 1 .load128 (m 16 16),
   .vecBinOp (.add .i32x4),
   f32c 0x3FC00000, .vecSplat .f32x4,
   f32c 0x40000000, .vecSplat .f32x4, f32c 0x40400000, .vecSplat .f32x4,
   .vecTernOp (.relaxedMAdd .f32),
   .vecShuffle (v128 [0, 17, 2, 19, 4, 21, 6, 23, 8, 25, 10, 27, 12, 29, 14, 31]),
   .vecExtract .i8x16 (some .unsigned) 3,
   .vecConst (v128 ((List.replicate 8 0) ++ List.replicate 8 255)),
   .vecTest (.allTrue .i32x4),
   .binOp (.i32 .add)]

def numeric : List BInstr :=
  [lg 0, .const (.f64 0xC004000000000000), .unOp (.i32 (.truncSat .f64 .signed)),
   .i64ExtendI32 .unsigned, .storeS 0 (m 4 4) .i64 .w32,
   i64c 3, .loadS 1 (m 0 1) .i64 .w16 .signed, .unOp (.f64 (.convert .i64 .signed))]

def hintsBody : List BInstr :=
  [.block () none [lg 0, .brIf 0],
   lg 0, .if () (some (.valType .i32)) [i32c 1] [i32c 2]]

def fam : Module where
  types := famTypes
  functions := [0, 8, 9, 6, 10, 11, 12, 6, 14, 6]
  tables := [{ type := ⟨{ min := 1, max := none }, ⟨true, .func⟩⟩ }]
  memories := [{ min := 1, max := some 2, shared := true },
               { min := 1, max := none, addressType := .i64 }]
  tags := [6, 7]
  elem := [{ type := ⟨false, .func⟩, init := [[.refFunc 0]], mode := .declare }]
  code := [⟨[], [lg 0]⟩, ⟨[], switching⟩, ⟨[], wide⟩, ⟨[], atomics⟩, ⟨[], descriptors⟩,
           ⟨[], gc⟩, ⟨[], exceptions⟩, ⟨[], simd⟩, ⟨[], numeric⟩, ⟨[], hintsBody⟩]

#guard isOk (checkModule fam)
#guard isInvalid (checkModule fam (cd := false))

/-- Replace the body of function `k`. -/
def withBody (k : Nat) (b : List BInstr) : Module :=
  { fam with code := fam.code.set k ⟨[], b⟩ }

-- Threads: an underaligned atomic access inside an otherwise ordinary body.
#guard isInvalid (checkModule (withBody 3 (atomics.set 2 (.atomic 0 (.rmw .add .i32 none) (m 0 1)))))
-- Threads: a shared memory without a maximum.
def badShared : List Limits :=
  [{ min := 1, max := none, shared := true }, { min := 1, max := none, addressType := .i64 }]
#guard isInvalid (checkModule { fam with memories := badShared })
-- Custom page sizes: a page size of 2^8.
def withPage (p : Nat) : Module :=
  { fam with memories := fam.memories ++ [{ min := 0, max := none, pageSizeLog2 := some p }] }
#guard isInvalid (checkModule (withPage 8))
#guard isOk (checkModule (withPage 0))
-- Stack switching: the handler block does not receive the continuation.
#guard isInvalid (checkModule (withBody 1 ((switching.set 0 (.block () (some (.valType .i32))
  [i32c 7, lg 0, .resume 1 [.onLabel 0 0], .return])).set 1 .nop)))
-- Stack switching: `cont.new` of a function of the wrong type.
#guard isInvalid (checkModule (withBody 1 (switching.set 4 (.contNew 1) |>.set 3 (.refNull .func))))
-- Stack switching: `suspend` leaves an `i32`, so `i64.add` below it is ill-typed.
#guard isInvalid (checkModule (withBody 1 (switching ++ [.binOp (.i64 .add)])))
-- Wide arithmetic: one operand short.
#guard isInvalid (checkModule (withBody 2 (wide.drop 1)))
-- Custom descriptors: a type with a descriptor needs `struct.new_desc`.
#guard isInvalid (checkModule (withBody 4 ([i32c 1, .structNew 4, .drop] ++ descriptors)))
-- Custom descriptors: `ref.get_desc` of a type without a descriptor.
#guard isInvalid (checkModule (withBody 4 (descriptors.set 3 (.refGetDesc 2))))
-- Custom descriptors: the descriptor operand of `ref.cast_desc_eq` must be `$vt`.
#guard isInvalid (checkModule (withBody 4 (descriptors.set 6 (i32c 0))))
-- Core inside an extended module: `ref.func` of an undeclared function.
#guard isInvalid (checkModule { fam with elem := [] })
-- Core inside an extended module: a branch to a missing label, a type mismatch.
#guard isInvalid (checkModule (withBody 9 [.block () none [lg 0, .brIf 5]]))
#guard isInvalid (checkModule (withBody 6 (exceptions.set 2 (.binOp (.i64 .add)))))
-- Core inside an extended module: the legacy `catch` handler must produce the result.
#guard isInvalid (checkModule (withBody 6 (exceptions.set 1
  (.try () (some (.valType .i32)) [i32c 1] [(1, [.drop])] (some [i32c 2])))))
-- Types: a continuation of a struct type; a forward reference out of the group.
def contOfStruct : BRecType := #[(none, { typ := .cont 2, supertype := none, final := true })]
def forwardArr : BRecType :=
  #[(none, { typ := .array ⟨true, .value (rf true (.type 20))⟩, supertype := none, final := true })]
#guard isInvalid (checkModule { fam with types := famTypes ++ [contOfStruct] })
#guard isInvalid (checkModule { fam with types := famTypes.set 2 forwardArr })

/-! ## Local initialization (3.0 non-defaultable locals) -/

def localsFam (body : List BInstr) : Module :=
  { fam with code := fam.code.set 0 ⟨[rf false (.type 1)], body ++ [lg 0]⟩ }

#guard isInvalid (checkModule (localsFam [lg 1, .drop]))
#guard isOk (checkModule (localsFam [.block () none [.unreachable], .refFunc 0, .contNew 1,
  .localSet 1, lg 1, .drop]))
-- Initialization inside a block is forgotten at its `end`.
#guard isInvalid (checkModule (localsFam [.block () none [.refFunc 0, .contNew 1, .localSet 1],
  lg 1, .drop]))
#guard isOk (checkModule (localsFam [.refFunc 0, .contNew 1, .localSet 1, lg 1, .drop]))

/-! ## Canonical type equivalence -/

-- Two structurally equal singleton groups define the same type: a `ref.cast` result of one
-- may be returned as the other.
def eqvModule (second : BCompType) : Module where
  types := [#[(none, { typ := .struct #[fld false (.value .i32)], supertype := none, final := true })],
            #[(none, { typ := second, supertype := none, final := true })],
            fnT [rf true .any] [rf true (.type 0)]]
  functions := [2]
  code := [⟨[], [lg 0, .refCast ⟨true, .type 1⟩]⟩]

#guard isOk (checkModule (eqvModule (.struct #[fld false (.value .i32)])))
#guard isInvalid (checkModule (eqvModule (.struct #[fld false (.value .i64)])))

/-! ## SIMD operator existence agrees with the T1 encoder -/

def shapes : List VecShape := [.i8x16, .i16x8, .i32x4, .i64x2, .f32x4, .f64x2]
def signs : List (Option Signage) := [none, some .signed, some .unsigned]

def binOps : List VecBinOp :=
  shapes.flatMap (fun s => [.add s, .sub s, .mul s, .eq s, .ne s, .relaxedMin s, .relaxedMax s]) ++
  shapes.flatMap (fun s => signs.flatMap fun g => [.min g s, .max g s, .lt g s, .gt g s, .le g s, .ge g s])

#guard binOps.all fun op =>
  vecBinExists op == (Binary.run (Binary.instrs [.vecBinOp op])).toBool

end

end Silmaril.Wasm.Wax.Full.Validate.ModuleTests
