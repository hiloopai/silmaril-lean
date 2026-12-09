module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnOutput.Defs

/-! # Resolution and validation of the `LCall` family: definitions

* `LCTreeTyped ws c`: **typing of calls** in a tree. Every `call j` targets an existing function
  whose width, in the width list `ws`, is the tree's width. Local reads are in range and of the
  function's width by construction (`Fin (2 + nl)`, one width per function).
* `LCFnTyped ws f`, `LCTyped fs`: every write and the value of every function are typed, with
  `ws` the functions' widths.
* `lcPayload fs`: the resolved payload, explicitly. It has the two function types, function `i`
  at its width's type, every function exported under its name, and function `i`'s code with
  `nl` declared locals of its width and body `lcBcode f`.
* `lcOutput fs`: the resolver's output, with payload `lcPayload fs` and #9886's names.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- Every call targets a function of the tree's width in `ws`. -/
inductive LCTreeTyped (ws : List Silmaril.Wasm.IntType) {t : Silmaril.Wasm.IntType} {n : Nat} :
    LCTree t n → Prop
  | local (k : Fin n) : LCTreeTyped ws (.local k)
  | lit (b : BitVec t.width) : LCTreeTyped ws (.lit b)
  | bin (o : Silmaril.Wasm.IntBinOp) {a b : LCTree t n} (ha : LCTreeTyped ws a)
      (hb : LCTreeTyped ws b) : LCTreeTyped ws (.bin o a b)
  | call (j : Nat) {a b : LCTree t n} (hj : ws[j]? = some t) (ha : LCTreeTyped ws a)
      (hb : LCTreeTyped ws b) : LCTreeTyped ws (.call j a b)

/-- Every write and the value of `f` are typed. -/
def LCFnTyped (ws : List Silmaril.Wasm.IntType) (f : LCFn) : Prop :=
  (∀ w ∈ f.ws, LCTreeTyped ws w.2) ∧ LCTreeTyped ws f.e

/-- Every function of `fs` is typed against the functions' widths. -/
def LCTyped (fs : List (String × LCFn)) : Prop :=
  ∀ p ∈ fs, LCFnTyped (fs.map fun q => q.2.t) p.2

/-- The resolved payload of `multiLowered (lcFns fs)`. -/
def lcPayload (fs : List (String × LCFn)) : Target.Module where
  types := [mgroup .i32, mgroup .i64]
  functions := fs.map fun p => tyNum p.2.t
  exports := fs.zipIdx.map fun (p, i) => { name := p.1, kind := .func, index := i }
  code := fs.map fun p =>
    { locals := List.replicate p.2.nl (bval p.2.t), body := lcBcode p.2 }

/-- The resolver's output of `multiLowered (lcFns fs)`. -/
def lcOutput (fs : List (String × LCFn)) : Target.Output :=
  { payload := lcPayload fs, metadata := { names := multiNames (lcFns fs) } }

end Silmaril.Wasm.Wax.Full.Decompile.Param
