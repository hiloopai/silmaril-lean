module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Defs
public import Silmaril.Wasm.Binary.Core.Modules
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteResolve.Defs

@[expose] public section

/-! # The production writer's output for the one-function `(i32, i32) → i32` model

This topic concerns the production Wasm writer `Binary.outputBytes`, the writer that
`Pipeline.compile` runs. It does not concern the certified encoder `Binaryen.Exe.encodeModule?`.

`oneFuncOut body` is the resolved output of the single-function lowered shape
`oneFuncLowered .i32` with resolved body `body`:
* the payload has one final type `(i32, i32) → i32`, one function of type 0, the export
  `"run"`, and one code entry with no locals and the given body;
* the metadata holds only the `name` maps that the resolver derives from the text identifiers:
  function `f_0`, locals `x_0` and `x_1`, and type `t_0`;
* the encoding is the default one: no import groups, so the framing is core.

R's published resolved output `itOutput c a b` (#9558) is `oneFuncOut (itBcode c a b)` by
`rfl`; `OneFuncWriter.Thms` states this as `itOutput_eq`.

The writer's bytes for this output are `frameBytes bb`, where `bb` is what the expression writer
emits for the body:
* `headBytes`: the magic number and version, then the type, function and export sections;
* the code section around `bb`, which is the one variable part;
* `nameSecBytes`: the custom `name` section. It is fixed, because the metadata is fixed.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Target
open Silmaril.Wasm.Wax.Full.Binary (uleb)

/-- The function type `(i32, i32) → i32`, unnamed parameters. -/
def runType : BFuncType := { params := #[(none, .i32), (none, .i32)], results := #[.i32] }

/-- The final subtype of `runType`. -/
def runSub : BSubType := { typ := .func runType, supertype := none, final := true }

/-- The resolved payload: one type, one function of type 0 exported as `"run"`, and one code
entry with no locals and body `body`. -/
def oneFuncPayload (body : List BInstr) : Target.Module :=
  { types := [#[(none, runSub)]]
    functions := [0]
    exports := [{ name := "run", kind := .func, index := 0 }]
    code := [{ locals := [], body := body }] }

/-- The `name` maps the resolver derives: function `f_0`, locals `x_0`, `x_1`, type `t_0`. -/
def oneFuncNames : Names :=
  { functions := [(0, "f_0")], locals := [(0, [(0, "x_0"), (1, "x_1")])], types := [(0, "t_0")] }

/-- The resolved output: the payload, the `name` maps, and the default encoding. -/
def oneFuncOut (body : List BInstr) : Output :=
  { payload := oneFuncPayload body, metadata := { names := oneFuncNames } }

/-- The magic number and version, then the type, function and export sections. -/
def headBytes : List UInt8 :=
  [0, 97, 115, 109, 1, 0, 0, 0, 1, 7, 1, 96, 2, 127, 127, 1, 127, 3, 2, 1, 0,
   7, 7, 1, 3, 114, 117, 110, 0, 0]

/-- The content of the code section around expression bytes `bb`: one entry, whose size is
the empty locals vector plus `bb`. -/
def codeContent (bb : List UInt8) : List UInt8 := [1] ++ uleb (bb.length + 1) ++ ([0] ++ bb)

/-- The `name` section's payload: subsections 1 (functions), 2 (locals) and 4 (types). -/
def nameMapBytes : List UInt8 :=
  [1, 6, 1, 0, 3, 102, 95, 48, 2, 13, 1, 0, 2, 0, 3, 120, 95, 48, 1, 3, 120, 95, 49, 4, 6, 1, 0, 3,
   116, 95, 48]

/-- The custom section `name`: id 0, size 36, the name `"name"`, the payload. -/
def nameSecBytes : List UInt8 := [0, 36, 4, 110, 97, 109, 101] ++ nameMapBytes

/-- The writer's bytes for `oneFuncOut body`, where `bb` is the body's expression bytes. -/
def frameBytes (bb : List UInt8) : List UInt8 :=
  headBytes ++ ([10] ++ uleb (codeContent bb).length ++ codeContent bb) ++ nameSecBytes

/-- The bytes the production writer emits for the resolved code `BTree.bcode32 e` of an `i32`
tree:
* `local.get k` is `0x20 k`;
* an operator is its operands' bytes, then its one-byte `i32` opcode;
* a block is `0x02 0x7F`, the body, then `end`. -/
def wbytes32 : BTree → List UInt8
  | .local k => [0x20, k.val.toUInt8]
  | .bin o a b => wbytes32 a ++ wbytes32 b ++ [(Binary.binOpCode (tnum .i32 o)).toUInt8]
  | .blk e => [0x02, 0x7F] ++ wbytes32 e ++ [0x0B]

/-- The expression bytes the production writer emits for R's resolved body `itBcode c a b`: the
condition, `if (result i32)`, the then branch, `else`, the else branch, `end`, then the
expression's `end`. `OneFuncWriter.Thms` proves that the writer emits exactly these bytes
(`emits_itBcode`). -/
def itBodyBytes (c a b : BTree) : List UInt8 :=
  wbytes32 c ++ [0x04, 0x7F] ++ wbytes32 a ++ [0x05] ++ wbytes32 b ++ [0x0B, 0x0B]

/-- The byte length of `wbytes32 e`. -/
def wlen32 : BTree → Nat
  | .local _ => 2
  | .bin _ a b => wlen32 a + wlen32 b + 1
  | .blk e => wlen32 e + 3

/-! ## With one memory (memory32 profile)

`oneFuncMemOut n mx body` is `oneFuncOut body` with one memory: `i32`-addressed, not shared, with
the default page size, minimum `n` and optional maximum `mx`. Both bounds are below `2 ^ 32`, so
the limits are encoded with `u32` bounds, which every set of encoding forms accepts. -/

/-- The target limits of the memory. -/
def memLimits (n : Fin (2 ^ 32)) (mx : Option (Fin (2 ^ 32))) : Target.Limits :=
  { min := n.val, max := mx.map (·.val) }

/-- The output with one memory. -/
def oneFuncMemOut (n : Fin (2 ^ 32)) (mx : Option (Fin (2 ^ 32))) (body : List BInstr) : Output :=
  { payload := { oneFuncPayload body with memories := [memLimits n mx] },
    metadata := { names := oneFuncNames } }

/-- The bytes of the limits: the flag, the minimum, then the maximum if any. -/
def limBytes (n : Fin (2 ^ 32)) (mx : Option (Fin (2 ^ 32))) : List UInt8 :=
  [if mx.isSome then 1 else 0] ++ uleb n.val ++ ((mx.map fun m => uleb m.val).getD [])

/-- The memory section: id 5, its size, one entry. -/
def memSecBytes (n : Fin (2 ^ 32)) (mx : Option (Fin (2 ^ 32))) : List UInt8 :=
  [5] ++ uleb ([1] ++ limBytes n mx).length ++ ([1] ++ limBytes n mx)

/-- The writer's bytes for `oneFuncMemOut n mx body`, where `bb` is the body's expression
bytes: the type and function sections, the memory section, then the export, code and `name`
sections. -/
def frameMemBytes (n : Fin (2 ^ 32)) (mx : Option (Fin (2 ^ 32))) (bb : List UInt8) : List UInt8 :=
  headBytes.take 21 ++ memSecBytes n mx ++ headBytes.drop 21 ++
    ([10] ++ uleb (codeContent bb).length ++ codeContent bb) ++ nameSecBytes

/-- The Core module: `treeMod .i32 code` with the one memory. -/
def memMod (n : Fin (2 ^ 32)) (mx : Option (Fin (2 ^ 32))) (code : List Silmaril.Wasm.Instr) :
    Silmaril.Wasm.Module :=
  { treeMod .i32 code with
    memories := [⟨.i32, ⟨⟨n.val, by omega⟩, mx.map fun m => ⟨m.val, by omega⟩⟩⟩] }

end Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter
