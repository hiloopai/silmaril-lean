module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesResolve.Defs

@[expose] public section

/-! # A typed multi-function family that reads and writes declared locals and calls

#9928's `KTree` instance of `MultiFnWat` allows declared locals but never accesses them.
`LFn` (`LTree`) reads and writes any declared local but makes no calls. This family has both, at
one integer width `t` per function.

These are the shared definitions of the family. The WAT read-back (`LCallWat`), the resolver
facts (`LCallResolve`) and validation (`LCallValid`) each import this file, and none of them
imports another's proofs. It depends only on #9867's `MultiFnResolve` and `KTreesResolve`
definitions, not on any WAT or validator topic.

* `LCTree t n`: an expression over the locals `x_0, …, x_{n-1}`, constants of width `t`, binary
  operators of width `t`, and direct calls `call j a b` to `(t, t) → t` functions.
* `LCFn`: a function of width `t` with `nl` declared locals (`2 + nl < 2 ^ 32`). Its body is a
  list of writes `x_k := a` (any local, parameters included), then a value `e`.
* `lcTcode f`: the lowered body, in the shape of `dlTcode` / `KTree.tcode`: each write's code
  followed by `local.set $x_k`, then `e`'s code. `lcCode f` is its Core code.
* `LCFn.toM f = ⟨f.t, f.nl, lcTcode f⟩`, `lcFns fs` and `lcMod fs`: the functions as #9867
  `MFn`s, and the expected Core module.
* `LCTree.callsBelow n`: every call target is below `n`. This is all the read-back needs.
* `lcCallsOk fs`: **typing of calls**. Every call targets an existing function of the caller's
  width. Local reads and writes are same-width by construction: every local of an `LCFn` has
  its width.

This file holds definitions only.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- An expression of width `t` over `n` locals, with constants, operators and direct calls. -/
inductive LCTree (t : Silmaril.Wasm.IntType) (n : Nat) where
  | local (k : Fin n)
  | lit (b : BitVec t.width)
  | bin (o : Silmaril.Wasm.IntBinOp) (a b : LCTree t n)
  | call (j : Nat) (a b : LCTree t n)

/-- The post-order lowered code. -/
def LCTree.tcode {t : Silmaril.Wasm.IntType} {n : Nat} : LCTree t n → List Target.TInstr
  | .local k => [.localGet (.id (Convert.localName k.val))]
  | .lit b => [.const (tconst t b)]
  | .bin o a b => a.tcode ++ b.tcode ++ [.binOp (tnum t o)]
  | .call j a b => a.tcode ++ b.tcode ++ [tcall j]

/-- The post-order Core code. -/
def LCTree.code {t : Silmaril.Wasm.IntType} {n : Nat} : LCTree t n → List Silmaril.Wasm.Instr
  | .local k => [.localGet ⟨Convert.idx k.val⟩]
  | .lit b => [.intConst t b]
  | .bin o a b => a.code ++ b.code ++ [.intBinOp t o]
  | .call j a b => a.code ++ b.code ++ [.call ⟨Convert.idx j⟩]

/-- Every call target is below `nf`. -/
def LCTree.callsBelow {t : Silmaril.Wasm.IntType} {n : Nat} (nf : Nat) : LCTree t n → Bool
  | .local _ => true
  | .lit _ => true
  | .bin _ a b => a.callsBelow nf && b.callsBelow nf
  | .call j a b => decide (j < nf) && a.callsBelow nf && b.callsBelow nf

/-- Every call target exists in the width list `ws` and has the tree's width `t`. -/
def LCTree.callsOk {t : Silmaril.Wasm.IntType} {n : Nat} (ws : List Silmaril.Wasm.IntType) :
    LCTree t n → Bool
  | .local _ => true
  | .lit _ => true
  | .bin _ a b => a.callsOk ws && b.callsOk ws
  | .call j a b => ws[j]? == some t && a.callsOk ws && b.callsOk ws

/-- A function of width `t` with `nl` declared locals: writes `x_k := a`, then the value `e`. -/
structure LCFn where
  t : Silmaril.Wasm.IntType
  nl : Nat
  ws : List (Fin (2 + nl) × LCTree t (2 + nl))
  e : LCTree t (2 + nl)
  bounded : 2 + nl < 2 ^ 32

/-- The lowered body: each write's code and `local.set $x_k`, then the value's code. -/
def lcTcode (f : LCFn) : List Target.TInstr :=
  f.ws.flatMap (fun w => w.2.tcode ++ [.localSet (.id (Convert.localName w.1.val))]) ++
    f.e.tcode

/-- The Core body. -/
def lcCode (f : LCFn) : List Silmaril.Wasm.Instr :=
  f.ws.flatMap (fun w => w.2.code ++ [.localSet ⟨Convert.idx w.1.val⟩]) ++ f.e.code

/-- Every call of the function is below `nf`. -/
def LCFn.callsBelow (nf : Nat) (f : LCFn) : Bool :=
  f.ws.all (fun w => w.2.callsBelow nf) && f.e.callsBelow nf

/-- Every call of the function targets a function of its width in `ws`. -/
def LCFn.callsOk (ws : List Silmaril.Wasm.IntType) (f : LCFn) : Bool :=
  f.ws.all (fun w => w.2.callsOk ws) && f.e.callsOk ws

/-- The function as #9867's `MFn`. -/
def LCFn.toM (f : LCFn) : MFn := ⟨f.t, f.nl, lcTcode f⟩

/-- The functions as `MFn`s. -/
def lcFns (fs : List (String × LCFn)) : List (String × MFn) :=
  fs.map fun p => (p.1, p.2.toM)

/-- **Typing of calls**: every call targets an existing function of the caller's width. -/
def lcCallsOk (fs : List (String × LCFn)) : Bool :=
  fs.all fun p => p.2.callsOk (fs.map fun q => q.2.t)

/-- The Core module: the two types, function `i` with `nl` locals of its width and body
`f.code`, every function exported under its name. -/
def lcMod (fs : List (String × LCFn)) : Silmaril.Wasm.Module :=
  { types := [⟨[binSubType .i32]⟩, ⟨[binSubType .i64]⟩]
    funcs := fs.map fun p => Silmaril.Wasm.Func.mk (tyIdx p.2.t)
      (List.replicate p.2.nl (.num (.int p.2.t))) (lcCode p.2)
    exports := fs.zipIdx.map fun (p, i) => ⟨p.1, .func (fidx i)⟩ }

end Silmaril.Wasm.Wax.Full.Decompile.Param
