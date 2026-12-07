module

import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerPasses.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerPasses.Defs

/-! # Executable regression tests: the per-function premise `KFnLowers` is satisfiable

These `#guard`s run in the interpreter. They are executable evidence on samples only, not proofs.

`lowerModule_ktreesAstAt_of` assumes `KFnLowers` for every function, so it would be vacuous if
that premise could not hold. Here it holds on samples: for each function of each sample, at
`Loc.dummy` with body `[f.2.wax]`, production elaboration of the body (in the driver's context
`kFieldCtxAt` and environment `kEnvAt`, without globals) succeeds. Production `lowerFuncWith` on
the result is `kfnLowered i f name`, field by field (`fieldEq`, which rejects any instruction it
does not handle).

The samples are a self-call, a forward call, the four-function mixed-width sample, and escaped
or Unicode export names. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerPassesTests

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
  | .func i t l b e p, .func i' t' l' b' e' p' =>
      decide (i = i') && decide (t = t') && decide (l = l') && instrsEq b b' && decide (e = e') &&
        decide (p = p')
  | _, _ => false

def dT : KTyLocs := ⟨.dummy, .dummy, .dummy, .dummy, .dummy⟩
def dL (f : KFn) : KFnLocs :=
  ⟨.dummy, .dummy, .dummy, .dummy, .dummy, .dummy, .dummy, .dummy, .dummy, [f.2.wax]⟩

/-- `KFnLowers` for function `i`, computed. -/
def lowersOk (fs : List (String × KFn)) (i : Nat) (f : KFn) (name : String) : Bool :=
  let Ls := fs.map fun p => dL p.2
  let C := kFieldCtxAt fs dT dT Ls
  let E := kEnvAt fs dT dT Ls
  match (kfnAt i f name (dL f)).desc with
  | .func n typ (some s) (label, body) attrs =>
    match Elab.run { E with globals := [] }
        (Elab.elabFuncWith C.cfg (s.params.map (·.desc)) s.results body Loc.dummy label) with
    | .ok (typed, store) =>
      match Lower.lowerFuncWith C.lanes ⟨store, { C.info with sideRemap := fun _ _ => none }⟩ n typ
          (some s) typed attrs label with
      | .ok fld => fieldEq fld (kfnLowered i f name)
      | .error _ => false
    | .error _ => false
  | _ => false

def allOk (fs : List (String × KFn)) : Bool :=
  fs.zipIdx.all fun (p, i) => lowersOk fs i p.2 p.1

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

#guard [selfCall, forward, mixed, names].all allOk

-- The check is not vacuous: a width-mismatched call fails elaboration.
#guard !allOk [("a", ⟨.i32, .call 1 (.param 0) (.param 1)⟩), ("b", ⟨.i64, .param 0⟩)]

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerPassesTests
