module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTrees.Defs

@[expose] public section

/-! # Typed `KTree` functions with direct calls

`KTreeTyped ws c` is the static typing of a tree `c : KTree t` in a module whose function `j`
has type `(ws[j], ws[j]) → ws[j]`. It states each requirement of the target validator on the
tree's code explicitly:
* `param k`: local `k < 2`, which is a parameter of the caller's type `t`;
* `lit b`: a constant of type `t`;
* `bin o a b`: both operands and the result have type `t`;
* `call j a b`: **the callee's signature is the caller's**, `ws[j]? = some t`. So `j` is a
  function index and both operands and the result have type `t`.

It is the declarative form of the decidable `KTree.callsOk` (`KTreesValid.Thms`:
`kTreeTyped_iff`). A call index below the function count is not enough: a call from an `i32`
function to an `i64` function resolves, but is ill typed. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

/-- A tree of type `t` is well typed, in a module of functions of the widths `ws`. -/
inductive KTreeTyped (ws : List Silmaril.Wasm.IntType) {t : Silmaril.Wasm.IntType} :
    KTree t → Prop
  | param (k : Fin 2) : KTreeTyped ws (.param k)
  | lit (b : BitVec t.width) : KTreeTyped ws (.lit b)
  | bin (o : Silmaril.Wasm.IntBinOp) {a b : KTree t} (ha : KTreeTyped ws a)
      (hb : KTreeTyped ws b) : KTreeTyped ws (.bin o a b)
  | call (j : Nat) {a b : KTree t} (hj : ws[j]? = some t) (ha : KTreeTyped ws a)
      (hb : KTreeTyped ws b) : KTreeTyped ws (.call j a b)

/-- Every function's tree is typed, against the module's widths. -/
def KTreesTyped (fs : List (String × KFn)) : Prop :=
  ∀ p ∈ fs, KTreeTyped (fs.map fun q => q.2.1) p.2.2

end Silmaril.Wasm.Wax.Full.Decompile.Param
