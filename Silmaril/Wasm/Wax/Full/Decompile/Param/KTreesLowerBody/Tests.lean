module

import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerBody.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerBody.Defs

/-! # Production lowering at any depth and elaboration on samples

The example checks the code and state equation for any `LowTyped` body. The `#guard`s
below run production elaboration on samples in the interpreter.

`lowTypedB` is a Boolean mirror of `KTree.LowTyped`, constructor by constructor. For each
function of each sample, at `Loc.dummy` with body `[f.2.wax]`, production elaboration in the
driver's context `kFieldCtxAt` and environment `kEnvAt` returns a single typed instruction, and
`lowTypedB` accepts it under the returned store. The samples cover every node kind: parameters,
both literal widths with their signed extremes, infix operators, both rotations and calls. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerBodyTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

example (L : Lower.GC.LEnv) (T : Typing) (st : Lower.LState)
    (hloc : ∀ k : Fin 2,
      st.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val))
    (hremap : ∀ x, T.info.remap x = x) {t : Silmaril.Wasm.IntType} {c : KTree t}
    {ti : TypedInstr} (hty : KTree.LowTyped T t c ti) :
    ((Lower.lowerWith (Lower.lanesWith L) ti).run T).run st = .ok (c.tcode, st) :=
  lowerWith_lowTyped_total L T st hloc hremap hty

meta section

/-- The literal leaf: the spelling `s`, typed `v`. -/
def leafB (T : Typing) (v : ValType) (s : String) : TypedInstr → Bool
  | ti@(.mk (.int s') _ _) => s' == s && T.valType? ti == some v
  | _ => false

/-- A typed decompiler literal of signed value `z` at value type `v`, without the ascription. -/
def innerB (T : Typing) (v : ValType) (z : Int) : TypedInstr → Bool
  | ti@(.mk d _ h) =>
    Lower.Hints.isEmpty h &&
      if z < 0 then
        match d with
        | .unOp op x => decide (op.desc = .neg) && leafB T v (toString (-z).toNat) x
        | _ => false
      else leafB T v (toString z.toNat) ti

/-- A Boolean mirror of `KTree.LowTyped`. -/
def lowTypedB (T : Typing) : (t : Silmaril.Wasm.IntType) → KTree t → TypedInstr → Bool
  | _, .param k, .mk (.get x) _ h => x.desc == Convert.localName k.val && Lower.Hints.isEmpty h
  | .i32, .lit b, ti => innerB T .i32 b.toInt ti
  | .i64, .lit b, .mk (.cast v (.ascribed ty)) _ hc =>
    decide (ty = .i64) && Lower.Hints.isEmpty hc && innerB T .i64 b.toInt v
  | t, .bin o a b, .mk (.binOp op ta tb) _ h =>
    decide (Convert.intBinOp o = some op.desc) && Lower.Hints.isEmpty h &&
      T.valType? ta == some (ival t) && lowTypedB T t a ta && lowTypedB T t b tb
  | t, .bin o a b, .mk (.call (.mk (.structGet ta m) _ _) [tb]) _ h =>
    Convert.intBinOp o == none && m.desc == rotName o && Lower.Hints.isEmpty h &&
      T.valType? ta == some (ival t) && lowTypedB T t a ta && lowTypedB T t b tb
  | t, .call j a b, .mk (.call (.mk (.get f) am _) [ta, tb]) _ h =>
    f.desc == Convert.funcName j && am.cells.isEmpty && Lower.Hints.isEmpty h &&
      lowTypedB T t a ta && lowTypedB T t b tb
  | _, _, _ => false

def dT : KTyLocs := ⟨.dummy, .dummy, .dummy, .dummy, .dummy⟩
def dL (f : KFn) : KFnLocs :=
  ⟨.dummy, .dummy, .dummy, .dummy, .dummy, .dummy, .dummy, .dummy, .dummy, [f.2.wax]⟩

/-- `KFnElabsTo` for function `f`, computed with the tree `g` in place of `f`'s own. -/
def elabsToB (fs : List (String × KFn)) (f : KFn) (g : KTree f.1) : Bool :=
  let Ls := fs.map fun p => dL p.2
  let C := kFieldCtxAt fs dT dT Ls
  let E := kEnvAt fs dT dT Ls
  let L := dL f
  match Elab.run { E with globals := [] }
      (Elab.elabFuncWith C.cfg
        [(some ⟨Convert.localName 0, L.x0⟩, Convert.numType (.int f.1)),
         (some ⟨Convert.localName 1, L.x1⟩, Convert.numType (.int f.1))]
        [Convert.numType (.int f.1)] L.body L.field none) with
  | .ok ([ti], store) =>
    lowTypedB ⟨store, { C.info with sideRemap := fun _ _ => none }⟩ f.1 g ti
  | _ => false

def allOk (fs : List (String × KFn)) : Bool := fs.all fun p => elabsToB fs p.2 p.2.2

def l32 (v : Int) : KTree .i32 := .lit (BitVec.ofInt 32 v)
def l64 (v : Int) : KTree .i64 := .lit (BitVec.ofInt 64 v)

def selfCall : List (String × KFn) := [("a", ⟨.i32, .call 0 (.param 0) (.param 1)⟩)]
def mixed : List (String × KFn) :=
  [("a", ⟨.i32, .bin .sub (.param 0) (.param 1)⟩),
   ("b", ⟨.i64, .call 3 (l64 (-3)) (.param 1)⟩),
   ("c", ⟨.i32,
     .call 0 (.bin .rotl (l32 5) (.param 1)) (.call 2 (.param 0) (l32 (-2147483648)))⟩),
   ("d", ⟨.i64, .bin .add (.param 0) (l64 (-9223372036854775808))⟩),
   ("e", ⟨.i64, .bin .rotr (.param 0) (l64 9223372036854775807)⟩),
   ("f", ⟨.i32, .bin .mul (l32 2147483647) (.bin (.shr .unsigned) (.param 1) (l32 0))⟩)]

#guard allOk selfCall
#guard allOk mixed

-- The mirror is not vacuous: it rejects the elaborated body against a different tree.
#guard !elabsToB mixed ⟨.i32, .bin .sub (.param 0) (.param 1)⟩ (.bin .add (.param 0) (.param 1))
#guard !elabsToB mixed ⟨.i32, .bin .sub (.param 0) (.param 1)⟩ (.bin .sub (.param 1) (.param 0))
#guard !elabsToB mixed ⟨.i64, .bin .rotr (.param 0) (l64 9223372036854775807)⟩
  (.bin .rotl (.param 0) (l64 9223372036854775807))

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerBodyTests
