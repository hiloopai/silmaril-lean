module

import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Thms
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Domain.Thms
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Proposals.Thms
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Encodes.Thms
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Validate.Thms
import Silmaril.Wasm.Binaryen.Exe.Encode
import Silmaril.Wasm.Binary.Core.CompactImportsDecode
import Silmaril.Wasm.Tools.Print.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Domain.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Target.Proposals.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Validate.Thms
meta import Silmaril.Wasm.Binaryen.Exe.Encode
meta import Silmaril.Wasm.Binary.Core.CompactImportsDecode
meta import Silmaril.Wasm.Tools.Print.Defs

/-! # Tests of the Core bridge against the repository's certified Wasm tools

1. **Agreement with `Binaryen.Exe`.** A module in the certified encoder's profile is
   written by the Wax writer (`encodeCore`) byte for byte as `Binaryen.Exe.encodeModule?`
   writes it, and the certified decoder reads both back as the module.
2. **More families** (GC types, recursion groups and subtyping, typed references,
   exceptions, SIMD and relaxed SIMD, bulk memory, 64-bit memories, every element and
   data mode): again the same bytes as `Binaryen.Exe`, and the certified decoder reads
   them back (`encodeChecked`).
3. **Metadata and encoding.** A target output with names, compact-import groups, a
   written default table initializer, compilation priorities and `target_features`: its
   payload projects to a Core module and a layout that rebuild the same output bytes,
   and the compact-import decoder reads those bytes as the projection.
4. **Validator and text.** The certified validator accepts the projected modules, and
   `Tools.Print` prints them with a certified read-back.
5. **Instructions.** Every opcode-only target instruction family, projected and embedded
   back, has the same Wax encoding.
6. **Rejections**, one per non-representable class.
-/

namespace Silmaril.Wasm.Wax.Full.Bridge.Tests

meta section

open Silmaril.Wasm

def idx {k : IndexKind} (n : Nat) : Idx k := ⟨⟨n % 2 ^ 32, Nat.mod_lt _ (by decide)⟩⟩

def fn (ps rs : List ValType) : RecType := ⟨[⟨true, [], .func ⟨ps, rs⟩⟩]⟩

def ma (a o : Nat) : MemArg :=
  ⟨⟨a % 2 ^ 32, Nat.mod_lt _ (by decide)⟩, ⟨o % 2 ^ 64, Nat.mod_lt _ (by decide)⟩⟩

def lim (mn : Nat) (mx : Option Nat) : Limits :=
  ⟨⟨mn % 2 ^ 64, Nat.mod_lt _ (by decide)⟩, mx.map fun n => ⟨n % 2 ^ 64, Nat.mod_lt _ (by decide)⟩⟩

def i32c (n : Nat) : Instr := .intConst .i32 (BitVec.ofNat 32 n)

/- A valid module of the certified encoder's profile. -/
def sample : Module where
  types := [fn [.i32, .i32] [.i32], fn [] []]
  imports := [⟨"env", "f", .func (idx 0)⟩]
  memories := [⟨.i32, lim 1 (some 2)⟩]
  globals := [⟨⟨.var, .i32⟩, [i32c 7]⟩]
  tables := [⟨⟨.i32, lim 1 none, ⟨true, .abstract .func⟩⟩, [.refNull (.abstract .func)]⟩]
  funcs := [⟨idx 0, [.i64, .i64, .i32], [
      .localGet (idx 0), .localGet (idx 1), .intBinOp .i32 .add,
      .localGet (idx 0), .intLoad .i32 (some (.i8, .unsigned)) (idx 0) (ma 0 4),
      .intBinOp .i32 .mul,
      .block .empty [.localGet (idx 0), .brIf (idx 0)],
      .localGet (idx 4), .globalGet (idx 0), .localGet (idx 0), .select none, .drop,
      .floatConst .f64 0#64, .convert (.trunc .f64 .i32 .unsigned), .drop,
      i32c 1, i32c 3, .callIndirect (idx 0) (idx 0),
      .localGet (idx 1), .intRelOp .i32 (.ge .signed)]⟩,
    ⟨idx 1, [], [i32c 1, i32c 2, .call (idx 0), .drop, i32c 0, i32c 0, i32c 1,
      .memoryInit (idx 0) (idx 1), .dataDrop (idx 1)]⟩]
  elems := [⟨⟨true, .abstract .func⟩, [[.refFunc (idx 2)]], .active (idx 0) [i32c 0]⟩]
  data := [⟨⟨#[1, 2, 3]⟩, .active (idx 0) [i32c 8]⟩, ⟨⟨#[9]⟩, .passive⟩]
  exports := [⟨"main", .func (idx 2)⟩, ⟨"mem", .memory (idx 0)⟩]

def struct2 : SubType := ⟨false, [], .struct [⟨.var, .val .i32⟩, ⟨.const, .packed .i8⟩]⟩
def struct3 : SubType :=
  ⟨true, [idx 1], .struct [⟨.var, .val .i32⟩, ⟨.const, .packed .i8⟩, ⟨.var, .val .f64⟩]⟩
def arrayT : SubType := ⟨true, [], .array ⟨.var, .packed .i16⟩⟩
def refS : RefType := ⟨true, .typeIdx (idx 1)⟩

/- GC, exceptions, SIMD, relaxed SIMD, bulk memory, memory64, every segment mode. -/
def rich : Module where
  types := [fn [] [], ⟨[struct2, struct3, arrayT]⟩, fn [.ref refS] [.i32]]
  tags := [idx 0]
  memories := [⟨.i64, lim 1 none⟩, ⟨.i32, lim 0 (some 1)⟩]
  tables := [⟨⟨.i32, lim 2 (some 10), ⟨true, .abstract .func⟩⟩, [.refNull (.abstract .func)]⟩,
    ⟨⟨.i64, lim 1 none, ⟨false, .abstract .func⟩⟩, [.refFunc (idx 0)]⟩]
  globals := [⟨⟨.const, .ref ⟨true, .abstract .any⟩⟩, [.refNull (.abstract .none)]⟩,
    ⟨⟨.var, .v128⟩, [.vecConst (BitVec.ofNat 128 0x0102030405060708090a0b0c0d0e0f10)]⟩]
  funcs := [
    ⟨idx 0, [.v128, .ref refS], [
      .vecLoad .full (idx 0) (ma 4 16), .vecLoad (.splat .i32) (idx 0) (ma 2 0),
      .vecIntBinOp .i16x8 (.addSat .unsigned), .vecFloatUnOp .f64x2 .nearest,
      .vecConvert (.int .i16x8) (.int .i32x4) (.extend .high .signed),
      .vecConvert (.float .f64x2) (.int .i32x4) (.truncSat .unsigned true),
      .vecExtBinOp .i8x16 .i16x8 (.extmul .low .unsigned), .vecNarrow .i32x4 .i16x8 .signed,
      .vecIntRelOp .i64x2 (.lt .signed), .vecFloatRelOp .f32x4 .ge,
      .vecShiftOp .i8x16 (.shr .unsigned), .vecExtractLane (.int .i8x16) (some .signed) ⟨3, by decide⟩,
      .vecReplaceLane (.float .f64x2) ⟨1, by decide⟩, .vecSplat (.float .f32x4),
      .vecShuffle ((List.range 16).map fun n => ⟨n * 2 % 32, by omega⟩),
      .vecFloatTernOp .f32x4 .relaxedMadd, .vecIntTernOp .i32x4 .relaxedLaneSelect,
      .vecExtTernOp .i8x16 .i32x4 .relaxedDotAddS, .vecSwizzle .relaxedSwizzle,
      .vecTernOp .bitselect, .vecTestOp .anyTrue, .vecAllTrue .i64x2, .vecBitmask .i16x8,
      .vecLoadLane .i64 (idx 1) (ma 3 8) ⟨1, by decide⟩, .vecStore (idx 0) (ma 0 0),
      .localSet (idx 0),
      .tryTable (.value .i32) [.catch_ (idx 0) (idx 0), .catchAllRef (idx 0)] [
        i32c 1, .throw (idx 0)],
      .drop,
      i32c 5, i32c 6, .structNew (idx 1), .structGet (some .signed) (idx 1) (idx 1),
      .drop, .arrayNewFixed (idx 3) ⟨0, by decide⟩, .arrayLen, .drop,
      .refNull (.typeIdx (idx 2)), .refCast ⟨true, .typeIdx (idx 1)⟩,
      .brOnCast (idx 0) ⟨true, .abstract .any⟩ ⟨false, .abstract .i31⟩, .drop,
      i32c 3, .refI31, .i31Get .unsigned, .drop,
      .intConst .i64 0#64, .intConst .i64 0#64, i32c 9, .memoryCopy (idx 0) (idx 0),
      .tableSize (idx 1), .drop, .returnCall (idx 0)]⟩]
  elems := [
    ⟨⟨true, .abstract .func⟩, [[.refFunc (idx 0)]], .passive⟩,
    ⟨⟨false, .abstract .func⟩, [[.refFunc (idx 0)]], .declarative⟩,
    ⟨⟨true, .abstract .func⟩, [[.refNull (.abstract .func)], [.refFunc (idx 0)]],
      .active (idx 0) [i32c 1]⟩]
  data := [⟨⟨#[0xAA]⟩, .active (idx 1) [i32c 0]⟩, ⟨⟨#[]⟩, .passive⟩]
  exports := [⟨"f", .func (idx 0)⟩, ⟨"t", .table (idx 1)⟩, ⟨"tag", .tag (idx 0)⟩,
    ⟨"g", .global (idx 1)⟩]

def isOk {α ε : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

def bytesOf {ε : Type} (r : Except ε ByteArray) : List UInt8 :=
  match r with
  | .ok b => b.data.toList
  | .error _ => []

/-! ## 1. Agreement with the certified encoder on its profile -/

/- The Wax writer and `Binaryen.Exe.encodeModule?` write the same bytes. -/
#guard match encodeCore sample, Binaryen.Exe.encodeModule? sample with
  | .ok b, .ok b' => b.data.toList == b' && !b'.isEmpty
  | _, _ => false

/- The certified decoder reads them back as the module. -/
#guard match encodeCore sample with
  | .ok b => (Binary.Core.decode? b).any (moduleEq sample)
  | .error _ => false

/- `encodeChecked` and `decodeTarget` round-trip through bytes. -/
#guard match encodeCore sample with
  | .ok b => match decodeTarget b with
    | .ok t => bytesOf (encodeChecked { payload := t }) == b.data.toList
    | .error _ => false
  | .error _ => false

/-! ## 2. GC, exceptions, SIMD and relaxed SIMD, memory64, every segment mode -/

/- `rich` is not a valid module (it is a syntax test), but both encoders write it, byte
for byte the same, and the certified decoder reads the Wax writer's bytes back as the
module. -/
#guard match encodeCore rich, Binaryen.Exe.encodeModule? rich with
  | .ok b, .ok b' => b.data.toList == b' && !b'.isEmpty
  | _, _ => false
#guard match toTarget rich with
  | .ok t => isOk (encodeChecked { payload := t })
  | .error _ => false

/- Projection after embedding is the identity (`toCoreModule_toTarget`, run). -/
#guard match toTarget rich with
  | .ok t => match toCoreModule t with
    | .ok (m, _) => moduleEq m rich
    | .error _ => false
  | .error _ => false

/-! ## 3. Metadata and encoding beside the bridge -/

open Target in
def layoutTable : Target.Table :=
  { type := ⟨{ min := 1, max := none }, ⟨true, .func⟩⟩, init := some [.refNull .func] }

def layoutNames : Target.Names :=
  { module := some "m", functions := [(4, "run"), (0, "a")], locals := [(4, [(0, "x")])] }

open Target in
/- A target output whose payload is in the Core subset, with metadata (names, a
compilation priority, `target_features`), compact-import grouping, and a written default
table initializer. -/
def withLayout : Target.Output where
  payload := {
    types := [#[(none, { typ := .func ⟨#[], #[]⟩, supertype := none, final := true })]]
    imports := [⟨"env", "a", .func false 0⟩, ⟨"env", "b", .global ⟨false, .i32⟩⟩,
      ⟨"js", "mem", .memory { min := 1, max := some 3 }⟩,
      ⟨"env", "c", .func false 0⟩, ⟨"env", "d", .func false 0⟩]
    functions := [0, 0]
    tables := [layoutTable]
    code := [{ locals := [.i32, .i32, .f64], body := [.call 0, .nop] },
      { locals := [], body := [.globalGet 0, .drop] }]
    exports := [⟨"run", .func, 4⟩] }
  metadata := {
    names := layoutNames
    targetFeatures := [(0x2B, "bulk-memory")]
    code := [(0, { priority := some ⟨3, some 1⟩ })] }
  encoding := { importGroups := [.byModule 2, .single, .byModuleAndDesc 2] }

/- The projection and its layout rebuild the payload; with the same metadata and
encoding the output has the same bytes. -/
#guard match toCoreModule withLayout.payload with
  | .ok (m, l) => match toTargetModule m l with
    | .ok t => bytesOf (Full.Binary.outputBytes { withLayout with payload := t }) ==
          bytesOf (Full.Binary.outputBytes withLayout)
        && !(bytesOf (Full.Binary.outputBytes withLayout)).isEmpty
    | .error _ => false
  | .error _ => false

/- The layout records the written table initializer. -/
#guard match toCoreModule withLayout.payload with
  | .ok (m, l) => l.tableInit == [false] && m.imports.length == 5 && m.funcs.length == 2
  | .error _ => false

/- The compact-import decoder reads the output's bytes as the Core projection. Name,
priority and feature sections are custom sections, which it skips. -/
#guard match toCoreModule withLayout.payload, Full.Binary.outputBytes withLayout with
  | .ok (m, _), .ok b => match Binary.Core.CompactImports.Decode.decodeModule b with
    | .ok m' => moduleEq m m'
    | .error _ => false
  | _, _ => false

/- The output, with compact-import framing, is checked against the compact-import
decoder. Names, hints and priorities, and `target_features` are custom sections and do not
affect the check. -/
#guard framing withLayout.encoding == .compactImports && isOk (encodeChecked withLayout)

/- The same output written with single imports has core framing, and is checked against
the certified decoder. -/
#guard framing ({ withLayout with encoding := {} } : Target.Output).encoding == .core
  && isOk (encodeChecked { withLayout with encoding := {} })

/- With the plain layout, a default table initializer is not written (as Binaryen.Exe
writes it); with `tableInit = [false]` it is, and both project to the same Core module. -/
#guard match toCoreModule withLayout.payload with
  | .ok (m, l) => match toTargetModule m { l with tableInit := [true] } with
    | .ok t => (t.tables.map (·.init.isNone)) == [true]
        && (match toCoreModule t with | .ok (m', _) => moduleEq m m' | .error _ => false)
    | .error _ => false
  | .error _ => false

/-! ## 4. Validator and text -/

#guard (validateCore? withLayout.payload).isSome
#guard match toTarget sample with
  | .ok t => (validateCore? t).isSome
  | .error _ => false
/- The certified validator rejects an ill-typed body; so does the bridge's validator. -/
#guard match toTarget { sample with funcs := [⟨idx 1, [], [.drop]⟩] } with
  | .ok t => (validateCore? t).isNone
  | .error _ => false

/- The text of the Wax writer's bytes, by `Tools.Print` with its certified read-back. -/
#guard match encodeCore sample with
  | .ok b => match Tools.Print.printModule {} b with
    | .ok p => p.certified && moduleEq p.module sample
    | .error _ => false
  | .error _ => false

/-! ## 5. Instructions: projection and embedding keep the Wax encoding -/

open Target in
def targetInstrs : List BInstr :=
  [.unOp (.i32 .clz), .unOp (.i64 (.extendS .w32)), .unOp (.f32 (.convert .i64 .unsigned)),
   .unOp (.i64 (.truncSat .f64 .signed)), .unOp (.f64 .reinterpret), .unOp (.i32 .eqz),
   .binOp (.i64 (.shr .unsigned)), .binOp (.f32 .copySign), .binOp (.i32 (.le .signed)),
   .binOp (.f64 .ge), .i32WrapI64, .i64ExtendI32 .unsigned, .f32DemoteF64, .f64PromoteF32,
   .const (.i32 0xFFFFFFFF), .const (.f64 0x3FF0000000000000),
   .vecUnOp (.extend .high .w32 .unsigned), .vecUnOp (.convert .f64 .signed),
   .vecUnOp (.extAddPairwise .unsigned .i16), .vecUnOp .demote, .vecUnOp (.relaxedTruncZero .signed),
   .vecBinOp (.min (some .unsigned) .i32x4), .vecBinOp (.max none .f64x2),
   .vecBinOp (.gt (some .signed) .i64x2), .vecBinOp (.lt none .f32x4), .vecBinOp .dot,
   .vecBinOp (.extMulHigh .signed .w32), .vecBinOp (.narrow .unsigned .i8), .vecBinOp .relaxedDot,
   .vecBinOp (.avgr .i16), .vecBinOp .q15MulrSat, .vecTernOp (.relaxedNMAdd .f64),
   .vecTernOp .relaxedDotAdd, .vecTest (.allTrue .i8x16), .vecShift (.shl .i64x2),
   .vecBitmask .i32x4, .vecBitselect, .vecSplat .i64x2, .vecExtract .i16x8 (some .unsigned) 7,
   .vecReplace .i8x16 15, .vecConst ⟨(List.range 16).toArray.map (·.toUInt8)⟩,
   .vecShuffle ⟨(List.range 16).toArray.map (·.toUInt8)⟩,
   .vecLoad 0 .load16x4U ⟨8, 8⟩, .vecLoadSplat 2 .i8 ⟨0, 1⟩, .vecLoadLane 1 .i16 ⟨4, 2⟩ 7,
   .vecStoreLane 0 .i32 ⟨0, 4⟩ 3, .loadS 1 ⟨16, 2⟩ .i64 .w32 .signed, .storeS 0 ⟨0, 1⟩ .i32 .w8,
   .load 3 ⟨2 ^ 40, 8⟩ .f64, .store 0 ⟨0, 4⟩ .f32,
   .block () (some (.typeUse 2)) [.br 0], .loop () none [.brTable [0, 1] 0],
   .if () (some (.valType .i32)) [.nop] [.unreachable],
   .tryTable () none [.catchRef 0 1] [.throwRef], .brOnCastFail 0 ⟨true, .any⟩ ⟨true, .type 3⟩,
   .refTest ⟨false, .eq⟩, .refNull .noExtern, .structSet 2 1, .arrayNewData 4 0,
   .arrayGet (some .unsigned) 4, .arrayCopy 4 4, .arrayInitElem 4 1, .callRef 2,
   .returnCallIndirect 1 2, .tableInit 1 2, .elemDrop 2, .memoryFill 1,
   .select (some [.ref ⟨true, .type 0⟩]), .externConvertAny, .anyConvertExtern, .refEq]

/- The independent predicate holds of each of them. -/
#guard targetInstrs.all inCore

/- Every listed target instruction crosses, and crosses back to itself (same bytes). -/
#guard targetInstrs.all fun t =>
  match toCoreInstr t with
  | .ok i => match toTargetInstr i with
    | .ok t' => match Full.Binary.instrBytes t, Full.Binary.instrBytes t' with
      | .ok b, .ok b' => b == b'
      | _, _ => false
    | .error _ => false
  | .error _ => false

/-! ## 6. Rejections, by class -/

/- A rejected instruction is outside the independent predicate too. -/
def rejects (t : Target.BInstr) (p : NonRep → Bool) : Bool :=
  !inCore t && match toCoreInstr t with
  | .error e => p e
  | .ok _ => false

def isFeature : NonRep → Bool | .feature _ => true | _ => false
def isNoOpcode : NonRep → Bool | .noOpcode _ => true | _ => false
def isRange : NonRep → Bool | .range .. => true | _ => false
def isAlign : NonRep → Bool | .alignment _ => true | _ => false

open Target in
#guard rejects (.contNew 0) isFeature && rejects (.resume 0 []) isFeature
  && rejects (.switch 0 0) isFeature && rejects .add128 isFeature
  && rejects (.mulWide .signed) isFeature && rejects .atomicFence isFeature
  && rejects (.atomic 0 .notify ⟨0, 4⟩) isFeature && rejects (.refGetDesc 0) isFeature
  && rejects (.refNull .cont) isFeature && rejects (.refNull (.exact 0)) isFeature
  && rejects (.try () none [] [] none) isFeature
  && rejects (.hinted {} .nop) (· == .hint)
  && rejects (.unOp (.i32 (.extendS .w32))) isNoOpcode
  && rejects (.vecBinOp (.mul .i8x16)) isNoOpcode
  && rejects (.vecBinOp (.lt (some .unsigned) .i64x2)) isNoOpcode
  && rejects (.vecTest (.allTrue .f32x4)) isNoOpcode
  && rejects (.loadS 0 ⟨0, 4⟩ .i32 .w32 .signed) isNoOpcode
  && rejects (.vecExtract .i32x4 (some .signed) 0) isNoOpcode
  && rejects (.br (2 ^ 32)) isRange && rejects (.vecReplace .i8x16 256) isRange
  && rejects (.load 0 ⟨2 ^ 64, 1⟩ .i32) isRange
  && rejects (.vecConst ⟨#[1, 2, 3]⟩) isRange
  && rejects (.load 0 ⟨0, 3⟩ .i32) isAlign && rejects (.load 0 ⟨0, 0⟩ .i32) isAlign
  && rejects (.load 0 ⟨0, 2 ^ 64⟩ .i32) isAlign

/- Core syntax that names no instruction is rejected by the embedding too. -/
#guard !isOk (toTargetInstr (.intUnOp .i64 (.extend .i64)))
  && !isOk (toTargetInstr (.vecIntBinOp .i64x2 (.min .signed)))
  && !isOk (toTargetInstr (.intLoad .i32 (some (.i32, .signed)) (idx 0) (ma 2 0)))
  && !isOk (toTargetInstr (.intLoad .i32 none (idx 0) (ma 64 0)))

def namedFunc : Target.BSubType := { typ := .func ⟨#[], #[]⟩, supertype := none, final := true }
def contType : Target.BSubType := { typ := .cont 0, supertype := none, final := true }

/- Module-level rejections, by the projection and by the independent predicate. -/
def rejectsModule (t : Target.Module) : Bool := !isOk (toCoreModule t) && !inCoreModule t

#guard match toTarget sample, toTarget rich with
  | .ok a, .ok b => inCoreModule a && inCoreModule b && inCoreModule withLayout.payload
  | _, _ => false

open Target in
#guard rejectsModule { imports := [⟨"m", "f", .func true 0⟩] }
  && rejectsModule { memories := [{ min := 1, max := none, shared := true }] }
  && rejectsModule { memories := [{ min := 1, max := none, pageSizeLog2 := some 0 }] }
  && rejectsModule { data := [⟨⟨#[]⟩, .declare⟩] }
  && rejectsModule { functions := [0] }
  && rejectsModule { types := [#[(some "t", namedFunc)]] }
  && rejectsModule { types := [#[(none, contType)]] }
  && rejectsModule { code := [{ locals := [], body := [.hinted {} .nop] }], functions := [0] }

/- Proposal features are rejected by `encodeChecked` as `nonRep`, not as framing or
readback failures. -/
#guard match encodeChecked { payload := { memories := [{ min := 1, max := none, shared := true }] } } with
  | .error (.nonRep (.feature _)) => true
  | _ => false

/- Layouts that do not match the module are rejected. -/
#guard !isOk (toTargetModule sample {})
  && !isOk (toTargetModule rich { tableInit := [true, true] })

/-! ## 7. The proposal guard and the representable domain -/

/- Representable payloads use no proposal (`inCoreModule_proposals`, run). -/
#guard match toTarget sample, toTarget rich with
  | .ok a, .ok b => a.proposals.isEmpty && b.proposals.isEmpty
      && withLayout.payload.proposals.isEmpty
  | _, _ => false

/- Payloads that use no proposal but are outside the shared domain, one per reason. -/
def outsideNoProposal (t : Target.Module) : Bool := t.proposals.isEmpty && !inCoreModule t

def bodyOf (b : List Target.BInstr) : Target.Module :=
  { functions := [0], code := [{ locals := [], body := b }] }

open Target in
#guard outsideNoProposal (bodyOf [.br (2 ^ 32)])
  && outsideNoProposal (bodyOf [.load 0 ⟨2 ^ 64, 4⟩ .i32])
  && outsideNoProposal (bodyOf [.load 0 ⟨0, 3⟩ .i32])
  && outsideNoProposal (bodyOf [.vecBinOp (.mul .i8x16)])
  && outsideNoProposal (bodyOf [.vecConst ⟨#[1, 2]⟩])
  && outsideNoProposal (bodyOf [.hinted { branch := some true } .nop])
  && outsideNoProposal { types := [#[(some "t", namedFunc)]] }
  && outsideNoProposal { data := [⟨⟨#[]⟩, .declare⟩] }
  && outsideNoProposal { functions := [0] }

/- An explicit page size, even the default 64 KiB, is outside the domain: only the
custom-page-sizes flag `0x08` can encode it. (Whether `proposals` reports it is T2's
choice, #7730; this check does not depend on it.) -/
open Target in
#guard !inCoreModule { memories := [{ min := 1, max := none, pageSizeLog2 := some 16 }] }

/- And payloads that use a proposal are outside it too. -/
#guard !(bodyOf [.atomicFence]).proposals.isEmpty && !inCoreModule (bodyOf [.atomicFence])

end

end Silmaril.Wasm.Wax.Full.Bridge.Tests
