module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnResolve.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLCallResolve

/-! # Production resolution of the shared `LCall` family's bodies

The body facts that read-back, resolution and validation of the shared `LCall` family
(`Param/LCall/Defs`, #9961) share. These are the explicit resolved body `lcBcode f` and its two properties:
* **`resolvesBodyC_lcBcode`**: production resolution reads the lowered body `lcTcode f` as
  exactly `lcBcode f` (#9867's `ResolvesBodyC`). The locals are `x_0, …, x_{nl+1}`, with
  parameters and declared locals, and every call is below the function count `nf`.
  `resolvesBodyC_toM` is the same fact in the form that #9867's `resolve_multiLowered` and
  #9886's `resolve_multiLowered_output` take for `lcFns fs`.
* **`toCore_lcBcode`**: the Core image of `lcBcode f` is `lcCode f`, when `nf ≤ 2 ^ 32`.

**Premises.** Only `f.callsBelow nf` (every call target exists) and, for the Core image,
`nf ≤ 2 ^ 32`. The local bound `2 + nl < 2 ^ 32` is `LCFn.bounded`. There is no fuel premise and
no typing premise: a call to a function of another width still resolves (see `LCallValid` for
typing).

**Method.** Structural recursion on the tree and the list of writes, through the merged closure
lemmas `ResolvesBodyC.{ofL, append, call, const}` and `ResolvesBodyL.{nil, localGet,
localSet, binOp}`, and the `toCore_*` lemmas of `LocShellResolve` and `MultiFnResolve`.

**Not here:** the module's resolution output and its validation (`LCallValid`), the WAT
read-back (`LCallWat`), and lowering.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The resolver reads a constant's spelling as `lcConst`. -/
theorem resolve_const_lcConst (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    Resolve.const (tconst t b) = .ok (lcConst t b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallResolveP.const_lc t b

/-- **A tree's lowered code resolves to its `bcode`**, when its calls are below `nf`. -/
theorem LCTree.resolvesBodyC_bcode {t : Silmaril.Wasm.IntType} {nf n : Nat} (c : LCTree t n)
    (hc : c.callsBelow nf = true) : ResolvesBodyC nf n c.tcode c.bcode :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallResolveP.tree c hc

/-- **A function's lowered body resolves to `lcBcode f`**, when its calls are below `nf`. -/
theorem resolvesBodyC_lcBcode {nf : Nat} (f : LCFn) (hc : f.callsBelow nf = true) :
    ResolvesBodyC nf (2 + f.nl) (lcTcode f) (lcBcode f) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallResolveP.body f hc

/-- The same, stated on the function's `MFn` (`LCFn.toM`). -/
theorem resolvesBodyC_toM {nf : Nat} (f : LCFn) (hc : f.callsBelow nf = true) :
    ResolvesBodyC nf (2 + f.toM.nl) f.toM.body (lcBcode f) :=
  resolvesBodyC_lcBcode f hc

/-- The Core image of a resolved constant. -/
theorem toCore_lcConst (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    Bridge.toCoreInstrs [.const (lcConst t b)] = .ok [.intConst t b] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallResolveP.toCore_const_lc t b

/-- The Core image of a tree's resolved code is its Core code. -/
theorem LCTree.toCore_bcode {t : Silmaril.Wasm.IntType} {nf n : Nat} (hnf : nf ≤ 2 ^ 32)
    (hn : n ≤ 2 ^ 32) (c : LCTree t n) (hc : c.callsBelow nf = true) :
    Bridge.toCoreInstrs c.bcode = .ok c.code :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallResolveP.toCore_tree hnf hn c hc

/-- **The Core image of `lcBcode f` is `lcCode f`.** -/
theorem toCore_lcBcode {nf : Nat} (hnf : nf ≤ 2 ^ 32) (f : LCFn) (hc : f.callsBelow nf = true) :
    Bridge.toCoreInstrs (lcBcode f) = .ok (lcCode f) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallResolveP.toCore_body hnf f hc

end Silmaril.Wasm.Wax.Full.Decompile.Param
