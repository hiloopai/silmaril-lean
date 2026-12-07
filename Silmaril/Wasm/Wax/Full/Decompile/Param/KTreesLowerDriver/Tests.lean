module

import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesResolve.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesRender.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesResolve.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesRender.Defs

/-! # Executable regression tests: production lowering is exactly `ktreesLowered`

These `#guard`s run in the interpreter. They are executable evidence on samples only, not proofs.
They do not prove `Task.lowerKTrees`.

**Exact structure, at the parser's locations.** `KTreesResolve.Tests` compares rendered WAT.
These compare the lowered text module field by field instead: the type groups, function names,
type uses, locals, every body instruction, exports and priorities (`modEq`). The comparison is
made for production `Lower.lowerModule` on `ktreesAst fs` and on the module production
`parseString` returns from the rendered text, so with the parser's real locations. The target
AST (`Target.Text.Module`) has no source locations, so equality there is exact equality of the
lowering's output.

**The comparator discriminates.** It rejects swapped call arguments, a renamed export, and
different modules.

**Not checked here: the depth bound.** Production elaboration fails beyond nesting depth
`Elab.dispatchFuel = 100000` (`elaboration: instructions nested too deeply`). So
`Task.lowerKTrees fs` needs a depth premise. A guard at that depth is too slow for the
interpreter, so the bound is recorded here and on #8720, not executed. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerDriverTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Target

def instrEq : TInstr → TInstr → Bool
  | .localGet x, .localGet y => decide (x = y)
  | .const a, .const b => decide (a = b)
  | .binOp a, .binOp b => decide (a = b)
  | .call x, .call y => decide (x = y)
  | _, _ => false

def instrsEq : List TInstr → List TInstr → Bool
  | [], [] => true
  | a :: as, b :: bs => instrEq a b && instrsEq as bs
  | _, _ => false

def fieldEq : Text.ModuleField → Text.ModuleField → Bool
  | .types r, .types r' => decide (r = r')
  | .func i t l b e p, .func i' t' l' b' e' p' =>
      decide (i = i') && decide (t = t') && decide (l = l') && instrsEq b b' && decide (e = e') &&
        decide (p = p')
  | _, _ => false

def fieldsEq : List Text.ModuleField → List Text.ModuleField → Bool
  | [], [] => true
  | a :: as, b :: bs => fieldEq a b && fieldsEq as bs
  | _, _ => false

def modEq (m n : Text.Module) : Bool := decide (m.name = n.name) && fieldsEq m.fields n.fields

def l32 (v : Int) : KTree .i32 := .lit (BitVec.ofInt 32 v)
def l64 (v : Int) : KTree .i64 := .lit (BitVec.ofInt 64 v)

def selfCall : List (String × KFn) := [("a", ⟨.i32, .call 0 (.param 0) (.param 1)⟩)]
def forward : List (String × KFn) :=
  [("a", ⟨.i32, .call 1 (.param 0) (l32 3)⟩), ("b", ⟨.i32, .param 1⟩), ("c", ⟨.i64, .param 0⟩)]
def mixed : List (String × KFn) :=
  [("a", ⟨.i32, .bin .sub (.param 0) (.param 1)⟩),
   ("b", ⟨.i64, .call 3 (l64 (-3)) (.param 1)⟩),
   ("c", ⟨.i32, .call 0 (.bin .rotl (l32 5) (.param 1)) (.call 2 (.param 0) (l32 (-2147483648)))⟩),
   ("d", ⟨.i64, .bin .add (.param 0) (l64 (-9223372036854775808))⟩)]
def names : List (String × KFn) :=
  [("é\"\\\n名", ⟨.i64, .bin .rotr (l64 7) (.param 0)⟩), ("", ⟨.i32, .lit 0⟩)]

def chain : Nat → KTree .i32
  | 0 => .param 0
  | n + 1 => .bin .add (chain n) (.param 1)

def onAst (fs : List (String × KFn)) : Bool :=
  match Lower.lowerModule (ktreesAst fs) with
  | .ok m => modEq m (ktreesLowered fs)
  | .error _ => false

def onParsed (fs : List (String × KFn)) : Bool :=
  match Render.render (ktreesAst fs) with
  | .error _ => false
  | .ok txt => match parseString txt with
    | .error _ => false
    | .ok p => match Lower.lowerModule p with
      | .ok m => modEq m (ktreesLowered fs)
      | .error _ => false

#guard [selfCall, forward, mixed, names, [("a", ⟨.i32, chain 300⟩)]].all onAst
#guard [selfCall, forward, mixed, names, [("a", ⟨.i32, chain 300⟩)]].all onParsed

#guard !modEq (ktreesLowered [("a", ⟨.i32, .call 0 (.param 0) (.param 1)⟩)])
  (ktreesLowered [("a", ⟨.i32, .call 0 (.param 1) (.param 0)⟩)])
#guard !modEq (ktreesLowered [("a", ⟨.i32, .param 0⟩)]) (ktreesLowered [("b", ⟨.i32, .param 0⟩)])
#guard !modEq (ktreesLowered mixed) (ktreesLowered forward)

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerDriverTests
