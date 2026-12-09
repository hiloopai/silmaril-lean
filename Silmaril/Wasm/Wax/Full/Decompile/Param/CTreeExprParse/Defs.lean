module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTree.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.CTree.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Fragment.ParseGrammar
public import Silmaril.Wasm.Wax.Full.Parse.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs

@[expose] public section

/-! # The size of a constant tree, and the receiver premise of the precedence theorem

* `CTree.csize` counts leaves and nodes. It sets the explicit fuel of the precedence theorem.
* `RecvOK t` is the constant rotation receiver lemma. It is word for word the statement of the
  parser lane's `CTreeRecvParse.operand_recvKinds` (#9050), which is not yet on `main`. The
  precedence theorem takes it as a premise until then. Production `operand` reads `recvKinds t b`
  as `litWax t b`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.LexInt

/-- The number of leaves and nodes of a constant tree. -/
def CTree.csize {t : Silmaril.Wasm.IntType} : CTree t → Nat
  | .param _ => 1
  | .lit _ => 1
  | .bin _ a b => a.csize + b.csize + 1

/-- The constant rotation receiver lemma, as a premise. -/
def RecvOK (t : Silmaril.Wasm.IntType) : Prop :=
  ∀ {ts : Array LToken} {i n : Nat} {b : BitVec t.width} {u : Token} {r : List Token},
    (KL ts).drop i = recvKinds t b ++ u :: r →
    ∃ x, frun (operand ts (n + 6)) i = .ok ((x, .plain), i + (recvKinds t b).length) ∧
      relocInstr Loc.dummy x = litWax t b

end Silmaril.Wasm.Wax.Full.Decompile.Param
