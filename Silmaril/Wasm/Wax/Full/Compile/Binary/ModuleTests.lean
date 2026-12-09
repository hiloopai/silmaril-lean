module

public import Silmaril.Wasm.Wax.Full.Compile.Emit.Defs
public meta import Silmaril.Wasm.Wax.Full.Compile.Emit.Defs

/-! # Golden test of the Wax module writer

`tests/wax-full/encode/module.wat` exercises every section the writer emits:
- recursive and subtype definitions;
- a single exact function import and two compact-import groups, one with a shared type;
- a table with an initializer;
- shared and custom-page-size memories;
- tags, globals, exports and a start function;
- four element-segment encodings;
- active and passive data on several memories;
- all four code-metadata hint sections;
- the extended `name` section.

The expected bytes are the whole binary written by the reference compiler `wax` v0.3.0,
run with `-X custom-descriptors -X compact-import-section --validate`
(`tests/wax-full/encode/golden.py … --module`). The same binary also passes
`wasm-tools` 1.264.0 `validate --features all`.
-/

namespace Silmaril.Wasm.Wax.Full.Binary.ModuleTests

public meta section

open Target

def hex (bs : List UInt8) : String :=
  String.join (bs.map fun b =>
    let d := "0123456789abcdef".toList
    String.ofList [d[b.toNat / 16]!, d[b.toNat % 16]!])

def i32c (i : Int) : BInstr := .const (.i32 (UInt32.ofInt i))
def lg (x : Nat) : BInstr := .localGet x
def funcT (ps rs : List BValType) : BCompType := .func ⟨(ps.map (none, ·)).toArray, rs.toArray⟩
def single (c : BCompType) : BRecType := #[(none, { typ := c, supertype := none, final := true })]
def gI32 : BGlobalType := ⟨false, .i32⟩
def bytesOf (s : String) : ByteArray := s.toUTF8

def fBody : List BInstr :=
  [.block () none [.loop () none [
     lg 0, .unOp (.i32 .eqz), .brIf 1,
     lg 1, lg 0, .binOp (.i32 .add), .localSet 1,
     lg 0, i32c 1, .binOp (.i32 .sub), .localSet 0, .br 0]],
   i32c 0, .call 0, .drop,
   lg 1, i32c 0, .tableGet 1, .callRef 0]

/-- Hints of `$f`, by instruction ordinal: `br_if` is the 5th instruction in pre-order,
`call` the 16th, `call_ref` the 21st. -/
def fHints : List (Nat × Hints Nat) :=
  [(4, { branch := some false }), (15, { freq := some 35 }), (20, { targets := some [(2, 75)] })]

def payload : Module where
  types := [
    #[(none, { typ := funcT [.i32] [.i32], supertype := none, final := true }),
      (none, { typ := .struct #[(none, ⟨false, .value .i32⟩),
                                (none, ⟨false, .value (.ref ⟨true, .type 1⟩)⟩)],
               supertype := none, final := false })],
    single (funcT [] []), single (funcT [.i32] []), single (funcT [.i64] [])]
  imports := [
    ⟨"env", "g", .func true 0⟩, ⟨"env", "a", .global gI32⟩, ⟨"env", "b", .global gI32⟩,
    ⟨"lib", "x", .func false 2⟩, ⟨"lib", "y", .memory { min := 1, max := none }⟩,
    ⟨"tags", "e", .tag 3⟩]
  functions := [0, 2]
  tables := [
    { type := ⟨{ min := 2, max := none }, ⟨true, .func⟩⟩ },
    { type := ⟨{ min := 1, max := none }, ⟨true, .type 0⟩⟩, init := some [.refNull (.type 0)] }]
  memories := [{ min := 1, max := some 4, shared := true },
               { min := 4096, max := none, pageSizeLog2 := some 0 }]
  tags := [4]
  globals := [{ type := ⟨true, .i32⟩, init := [i32c 64] }]
  exports := [⟨"mem", .memory, 1⟩, ⟨"f", .func, 2⟩, ⟨"t2", .tag, 1⟩]
  start := some 3
  elem := [
    { type := ⟨false, .func⟩, init := [[.refFunc 2], [.refFunc 0]], mode := .active 0 [i32c 0] },
    { type := ⟨true, .func⟩, init := [[.refFunc 2], [.refNull .func]], mode := .passive },
    { type := ⟨false, .func⟩, init := [[.refFunc 3]], mode := .declare },
    { type := ⟨true, .type 0⟩, init := [[.refFunc 2]], mode := .active 1 [i32c 0] }]
  code := [
    { locals := [.i32, .i32, .i64], body := fBody },
    { locals := []
      body := [.globalGet 0, .globalGet 1, .binOp (.i32 .add), .globalSet 2, .call 1,
               i32c 0, i32c 0, i32c 2, .memoryInit 1 1, .dataDrop 1, .elemDrop 1] }]
  data := [
    { init := bytesOf "hi", mode := .active 1 [i32c 8] },
    { init := ⟨#[0, 1]⟩, mode := .passive },
    { init := bytesOf "z", mode := .active 2 [i32c 0] }]

def metadata : Metadata where
  code := [(0, { hints := fHints, priority := some { compilation := 3, optimization := some 127 } })]
  names := {
    module := some "m"
    functions := [(0, "g"), (1, "x"), (2, "f"), (3, "init")]
    locals := [(2, [(0, "n"), (1, "acc"), (2, "tmp"), (3, "w")])]
    labels := [(2, [(0, "out"), (1, "again")])]
    types := [(0, "ft"), (1, "node"), (2, "v")]
    tables := [(0, "t"), (1, "tr")]
    memories := [(0, "ym"), (1, "mem"), (2, "small")]
    globals := [(0, "a"), (1, "b"), (2, "gl")]
    elem := [(1, "p")]
    data := [(0, "d0"), (1, "d1")]
    fields := [(1, [(0, "val"), (1, "next")])]
    tags := [(0, "e"), (1, "t2")] }

def fixture : Output where
  payload := payload
  metadata := metadata
  encoding := { importGroups := [.single, .byModule 2, .byModule 2, .single] }

#guard (outputBytes fixture).toOption.map (hex ·.toList) == some
  "0061736d01000000011c044e0260017f017f50005f027f0063010060000060017f0060017e0002310403656e760167200003656e76007e037f000201610162036c6962007f02017800020179020001047461677301650400030303020002040d02700002400063000001d0000b050802030104088020000d030100040607017f0141c0000b071003036d656d02010166000202743204010801030920040041000b020200057002d2020bd0700b03000103060141000b630001d2020b0c01030020196d657461646174612e636f64652e6272616e63685f68696e740102010c0100001f186d657461646174612e636f64652e696e7374725f6672657101020122012300221a6d657461646174612e636f64652e63616c6c5f746172676574730102012b02024b002a226d657461646174612e636f64652e636f6d70696c6174696f6e5f7072696f726974790102010002037f0a4c022e02027f017e024003402000450d01200120006a2101200041016b21000c000b0b410010001a20014100250114000b1b00230023016a24021001410041004102fc080101fc0901fc0d010b0b1403020141080b02686901020001020241000b017a00a601046e616d650002016d0110040001670101780201660304696e6974021301020400016e01036163630203746d70030177030f01020200036f75740105616761696e040e030002667401046e6f6465020176050802000174010274720611030002796d01036d656d0205736d616c6c070b030001610101620202676c08040101017009090200026430010264310a0e010102000376616c01046e6578740b080200016501027432"

-- A name map binding an index twice and a declarative data segment are rejected.
#guard (outputBytes { payload := {}, metadata := { names := { functions := [(0, "a"), (0, "b")] } } }).toOption.isNone
#guard (moduleBytes { data := [{ init := ⟨#[]⟩, mode := .declare }] }).toOption.isNone

/-- The top-level section ids of a binary. -/
partial def sectionIds (b : ByteArray) : List Nat :=
  let rec go (i : Nat) (acc : List Nat) : List Nat :=
    if i ≥ b.size then acc.reverse else
      let id := b[i]!.toNat
      let rec len (j sh n : Nat) : Nat × Nat :=
        let x := b[j]!.toNat
        if x < 128 then (n + x * 2 ^ sh, j + 1) else len (j + 1) (sh + 7) (n + (x % 128) * 2 ^ sh)
      let (n, j) := len (i + 1) 0 0
      go (j + n) (id :: acc)
  go 8 []

-- The fixture passes the structural check, and its emitted bytes are the writer's.
#guard match Full.emit [Full.TargetCheck.structural] fixture with
  | .ok e => e.wasm.toList == ((outputBytes fixture).toOption.map (·.toList)).getD []
  | .error _ => false

-- The reference output has the hint sections before the code and `name` last.
#guard (outputBytes fixture).toOption.map sectionIds ==
  some [1, 2, 3, 4, 5, 13, 6, 7, 8, 9, 12, 0, 0, 0, 0, 10, 11, 0]

-- The metadata-erased view keeps every standard section and no custom section.
#guard (Full.erasedBytes fixture).toOption.map sectionIds ==
  some [1, 2, 3, 4, 5, 13, 6, 7, 8, 9, 12, 10, 11]

-- Metadata and encoding choices do not reach the erased view's bytes.
#guard (Full.erasedBytes fixture).toOption.map (·.toList) ==
  (Full.erasedBytes { payload := payload, metadata := { targetFeatures := [(43, "x")] } }).toOption.map (·.toList)

-- An out-of-range export is not emitted.
#guard (Full.emit [Full.TargetCheck.structural]
  { fixture with payload := { payload with exports := [⟨"bad", .func, 9⟩] } }).toOption.isNone

-- The payload uses three post-3.0 proposals; the module would not be emitted with
-- custom descriptors disabled.
#guard payload.proposals == [.threads, .customDescriptors, .customPageSizes]
#guard (Full.emit [Full.TargetCheck.proposals (· != .customDescriptors)] fixture).toOption.isNone

-- Hints move between metadata and instructions without loss.
#guard match attachHints fHints fBody with
  | .ok b => (detachHints b).2.map (·.1) == fHints.map (·.1) &&
      (detachHints b).1.length == fBody.length && hasHints b
  | .error _ => false

-- Hints are metadata: a hinted payload, a hint past the end of the body, an import
-- group mixing modules and a group of differing descriptions are all rejected.
def hintedPayload : Output :=
  { payload := { payload with
      code := [{ locals := [], body := [.hinted { branch := some true } .nop] }]
      functions := [1] } }
def lateHint : Output :=
  { payload := payload
    metadata := { code := [(0, { hints := [(21, { branch := some true })] })] } }
def mixedGroup : Output :=
  { payload := payload, encoding := { importGroups := [.byModule 4] } }
def unsharedGroup : Output :=
  { payload := payload
    encoding := { importGroups := [.single, .byModuleAndDesc 2, .byModuleAndDesc 2] } }

#guard (outputBytes hintedPayload).toOption.isNone
#guard (outputBytes lateHint).toOption.isNone
#guard (outputBytes mixedGroup).toOption.isNone
#guard (outputBytes unsharedGroup).toOption.isNone

end

end Silmaril.Wasm.Wax.Full.Binary.ModuleTests
