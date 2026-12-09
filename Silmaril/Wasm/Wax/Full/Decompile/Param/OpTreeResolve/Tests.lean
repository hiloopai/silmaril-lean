module

import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeResolve.Defs
import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeResolve.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs

/-! # Executable regression tests: production lowering of the decompiled tree module

These `#guard`s run in the interpreter. They are not proofs. On complete enumerations they check
that production `Lower.lowerModule (treeAst t e)` agrees with the model `treeLowered t e`:

* the type group, compared field by field;
* the function's name, type use, locals, exports and priority;
* the body, compared instruction by instruction. Every instruction must be a `local.get` or a
  binary operator, as in `OpTree.tcode t e`.

The enumerations are all 62 trees of depth at most 1 over all fifteen operators, at `i32` and
`i64`, and all 590 trees of depth at most 2 over `-`, `*` and `.rotl`, at `i32`. This is the
lowering premise that `OpTreeResolve.Thms` leaves open. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeResolveTests

meta section

open Silmaril.Wasm.Wax.Full

def ops : List Silmaril.Wasm.IntBinOp :=
  [.add, .sub, .mul, .div .signed, .div .unsigned, .rem .signed, .rem .unsigned, .and, .or, .xor,
   .shl, .shr .signed, .shr .unsigned, .rotl, .rotr]

/-- Every tree of depth at most `d` over the operators `os`. -/
def allTrees (os : List Silmaril.Wasm.IntBinOp) : Nat → List OpTree
  | 0 => [.param 0, .param 1]
  | d + 1 => [.param 0, .param 1] ++ (os.flatMap fun o => (allTrees os d).flatMap fun a =>
      (allTrees os d).map fun b => OpTree.bin o a b)

/-- The instruction shapes that occur in tree bodies: `local.get` and binary operators. Anything
else maps to `none`, and the comparison below then fails. -/
def shape : Target.TInstr → Option (Option Target.TIdx × Option (Target.NumOp Target.IntBinOp Target.FloatBinOp))
  | .localGet x => some (some x, none)
  | .binOp op => some (none, some op)
  | _ => none

/-- Two bodies agree, both made only of these shapes. -/
def sameBody (b b' : List Target.TInstr) : Bool :=
  (b.map shape).all Option.isSome && decide (b.map shape = b'.map shape)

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

def lowersOk (t : Silmaril.Wasm.IntType) (e : OpTree) : Bool :=
  match Lower.lowerModule (treeAst t e) with
  | .ok m => m.name.isNone && sameFields m.fields (treeLowered t e).fields
  | .error _ => false

def depth1 : List OpTree := allTrees ops 1
def depth2 : List OpTree := allTrees [.sub, .mul, .rotl] 2

#guard depth1.length == 62
#guard depth2.length == 590
#guard depth1.all (lowersOk .i32)
#guard depth1.all (lowersOk .i64)
#guard depth2.all (lowersOk .i32)

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeResolveTests
