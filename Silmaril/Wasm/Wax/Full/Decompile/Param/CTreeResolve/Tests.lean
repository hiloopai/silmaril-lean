module

import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeResolve.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
import Silmaril.Wasm.Binaryen.Exe.Encode
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeResolve.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
meta import Silmaril.Wasm.Binaryen.Exe.Encode

/-! # Executable regression tests: production lowering of the decompiled constant-tree module

These `#guard`s run in the interpreter. They are executable evidence on samples only, not proofs.
In particular they do not prove `Task.lowerCTree`. They check three things:

* **Lowering against the model.** Production `Lower.lowerModule (ctreeAst t c)` agrees with
  `ctreeLowered t c`: the type group field by field; the function's name, type use, locals, exports
  and priority; and the body instruction by instruction. Every instruction must be a `local.get`, a
  `t.const` with exactly the model's spelling, or a binary operator.
* **Pinned constant spellings.** Production lowering writes `x_0 + -5` as `i32.const "-5"`, the
  `i32` minimum as `i32.const "-2147483648"`, and `(3 : i64)` as `i64.const "3"`. A body with a
  differently spelled constant is rejected.
* **Lower, then resolve.** Production `resolveToCore` of the production-lowered module has the same
  certified-encoder bytes as `treeMod t c.code`.

The enumerations are complete for their sizes:

* every tree of depth at most 1 over all fifteen operators, with leaves the two parameters and six
  constants, at `i32` and at `i64` (968 trees each);
* every tree of depth at most 2 over `-` and `.rotl`, with leaves `x_0`, `-5` and the minimum, at
  `i32` and at `i64` (885 trees each).

The constants are `0`, `1`, `-1`, `-5`, the signed maximum and the signed minimum at `i32`, and
`0`, `-1`, `3`, `2^32`, the signed maximum and the signed minimum at `i64`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeResolveTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

def ops : List Silmaril.Wasm.IntBinOp :=
  [.add, .sub, .mul, .div .signed, .div .unsigned, .rem .signed, .rem .unsigned, .and, .or, .xor,
   .shl, .shr .signed, .shr .unsigned, .rotl, .rotr]

def lit (t : Silmaril.Wasm.IntType) (v : Int) : CTree t := .lit (BitVec.ofInt t.width v)

def leaves32 : List (CTree .i32) :=
  [.param 0, .param 1] ++ [0, 1, -1, -5, 2147483647, -2147483648].map (lit .i32)

def leaves64 : List (CTree .i64) :=
  [.param 0, .param 1] ++
    [0, -1, 3, 4294967296, 9223372036854775807, -9223372036854775808].map (lit .i64)

/-- Every tree of depth at most `d` over the operators `os` and the leaves `ls`. -/
def allTrees {t : Silmaril.Wasm.IntType} (os : List Silmaril.Wasm.IntBinOp) (ls : List (CTree t)) :
    Nat → List (CTree t)
  | 0 => ls
  | d + 1 => ls ++ (os.flatMap fun o => (allTrees os ls d).flatMap fun a =>
      (allTrees os ls d).map fun b => CTree.bin o a b)

/-- The operand shape of an instruction: a `local.get` index, or a constant as its width (`true`
for `i64`) and its exact spelling. -/
def operand : Target.TInstr → Option (Option Target.TIdx × Option (Bool × String))
  | .localGet x => some (some x, none)
  | .const (.i32 s) => some (none, some (false, s))
  | .const (.i64 s) => some (none, some (true, s))
  | _ => none

/-- The operator of a binary-operator instruction. -/
def operator : Target.TInstr → Option (Target.NumOp Target.IntBinOp Target.FloatBinOp)
  | .binOp op => some op
  | _ => none

/-- An instruction is a `local.get`, an integer constant, or a binary operator. Anything else
makes the comparison below fail. -/
def known (i : Target.TInstr) : Bool := (operand i).isSome || (operator i).isSome

/-- Two bodies agree position by position, both made only of these shapes. -/
def sameBody (b b' : List Target.TInstr) : Bool :=
  b.all known && b'.all known && decide (b.map operand = b'.map operand) &&
    decide (b.map operator = b'.map operator)

/-- The two lowered modules agree field by field. -/
def sameFields : List Target.Text.ModuleField → List Target.Text.ModuleField → Bool
  | [.types g, .func i tu ls b ex pr], [.types g', .func i' tu' ls' b' ex' pr'] =>
    decide (g.toList.map (·.1) = g'.toList.map (·.1)) &&
      (g.toList.map fun (_, s) => (match s.typ with | .func f => some f | _ => none,
        s.supertype.isNone, s.final, s.descriptor.isNone, s.describes.isNone)) ==
      (g'.toList.map fun (_, s) => (match s.typ with | .func f => some f | _ => none,
        s.supertype.isNone, s.final, s.descriptor.isNone, s.describes.isNone)) &&
      decide (i = i') && decide (tu = tu') && decide (ls = ls') && sameBody b b' &&
      decide (ex = ex') && pr.isNone && pr'.isNone
  | _, _ => false

def lowersOk {t : Silmaril.Wasm.IntType} (c : CTree t) : Bool :=
  match Lower.lowerModule (ctreeAst t c) with
  | .ok m => m.name.isNone && sameFields m.fields (ctreeLowered t c).fields
  | .error _ => false

/-- Production lowering, then production `resolveToCore`, has the bytes of `treeMod t c.code`. -/
def resolvesOk {t : Silmaril.Wasm.IntType} (c : CTree t) : Bool :=
  match Lower.lowerModule (ctreeAst t c) with
  | .ok m => match resolveToCore m, Silmaril.Wasm.Binaryen.Exe.encodeModule? (treeMod t c.code) with
    | .ok w, .ok bs => match Silmaril.Wasm.Binaryen.Exe.encodeModule? w with
      | .ok bs' => bs == bs'
      | .error _ => false
    | _, _ => false
  | .error _ => false

/-- The production-lowered body. -/
def body {t : Silmaril.Wasm.IntType} (c : CTree t) : List Target.TInstr :=
  match Lower.lowerModule (ctreeAst t c) with
  | .ok m => match m.fields with
    | [_, .func _ _ _ b _ _] => b
    | _ => []
  | .error _ => []

-- Pinned constant spellings: on these samples, production folds the negation and drops the
-- ascription.
#guard sameBody (body (.bin .add (.param 0) (lit .i32 (-5))))
  [.localGet (.id "x_0"), .const (.i32 "-5"), .binOp (.i32 .add)]
#guard sameBody (body (lit .i32 (-2147483648))) [.const (.i32 "-2147483648")]
#guard sameBody (body (lit .i64 3)) [.const (.i64 "3")]
#guard sameBody (body (lit .i64 (-9223372036854775808))) [.const (.i64 "-9223372036854775808")]
-- The body comparison distinguishes spellings and widths.
#guard !sameBody [.const (.i32 "-5")] [.const (.i32 "5")]
#guard !sameBody [.const (.i64 "3")] [.const (.i32 "3")]
#guard !sameBody [.binOp (.i32 .add)] [.binOp (.i32 .sub)]
#guard !sameBody [.const (.i32 "-5")] [.const (.i32 "-5"), .const (.i32 "-5")]

def depth1i32 : List (CTree .i32) := allTrees ops leaves32 1
def depth1i64 : List (CTree .i64) := allTrees ops leaves64 1
def depth2i32 : List (CTree .i32) :=
  allTrees [.sub, .rotl] [.param 0, lit .i32 (-5), lit .i32 (-2147483648)] 2
def depth2i64 : List (CTree .i64) :=
  allTrees [.sub, .rotl] [.param 0, lit .i64 (-5), lit .i64 (-9223372036854775808)] 2

#guard depth1i32.length == 968
#guard depth1i64.length == 968
#guard depth2i32.length == 885
#guard depth2i64.length == 885
#guard depth1i32.all lowersOk
#guard depth1i64.all lowersOk
#guard depth2i32.all lowersOk
#guard depth2i64.all lowersOk
#guard depth1i32.all resolvesOk
#guard depth1i64.all resolvesOk
#guard depth2i32.all resolvesOk
#guard depth2i64.all resolvesOk

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeResolveTests
