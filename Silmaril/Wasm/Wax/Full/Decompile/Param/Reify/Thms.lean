module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Reify.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamReify

@[expose] public section

/-! # Reified operands: constant trees and direct calls

`Reifies C code nt x w` (`Reify.Defs`) says that `code` decompiles, at every production stage, as
one inline operand of numeric type `nt` that needs no hoisting. The stages are validation (`checkSeq`), the typed
fold (`Fold.foldSeq Stack.oracle`) and conversion (`Convert.term`), and the expression has no
block parameters.

* `reifies_ctree`: every constant tree is reified in any context whose locals 0 and 1 have its
  type. This is a restatement of the single-tree facts behind `decompile_ctreeMod`, with no new
  proof.
* `reifies_call`: a direct `call f` is reified when all of the following hold:
  - the context gives `f` a function type `ps → rs` (`C.funcs[f]` and `funcOfDef?`);
  - `ps` is exactly the list of the operands' numeric types, in order;
  - `rs` is exactly one numeric type `rt`.

  The code is the operands' code in order, then `call f`, and the Wax expression is
  `f_f(w₁, …, wₙ)` with the operands in the same order. Zero operands are included. The result
  type comes from the callee's type, not from a premise about the call.
* `reifies_local`: local `k` of any numeric type (floats included) is reified, given only its
  entry `⟨.set, nt⟩` in the context.
* `reifies_int`: an integer constant of any type is reified in any context, as `litWax t b`.
* `reifies_bin`: an integer binary operator on two reified operands of its width is reified,
  with expression `binBody o w₁ w₂`, so calls can sit under operators.
* `fold_reified` and `forest_reified` give the whole-body consequences: a reified body folds to
  the single tree `x` and converts to the single statement `w`.

**Reconstruction only:** these theorems state the shape the decompiler reconstructs (stack
values, fold tree, Wax expression). They make no claim about effects or semantics, and a direct
call may have observable effects.

**No acyclicity premise:** decompile does not depend on whether calls are recursive. A direct
self-call is valid Wasm and decompiles the same way.

**Not covered:**
* calls whose callee has zero or several results (`reifies_call` requires exactly one);
* operands that need hoisted statements;
* reference-typed parameters;
* `call_indirect`, `call_ref`, `return_call` and `return_call_ref`, which production decompile
  rejects as unsupported;
* assembling a module from reified bodies in general: it is proved for the constant-tree
  profile with calls (`KTrees.Thms`, `decompile_ktreesMod`);
* render, parse, lowering, float and binary readback.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile

/-- **Constant trees are reified** in any context whose locals 0 and 1 have the tree's type. -/
theorem reifies_ctree (C : Context) (t : Silmaril.Wasm.IntType)
    (hloc : ∀ k : Fin 2, C.locals[k.val]? = some ⟨.set, Ty.num (.int t)⟩) (c : CTree t) :
    Reifies C c.code (.int t) c.term c.wax :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.reifies_ctree C t hloc c

/-- **A direct call on reified operands is reified**, for a callee with one numeric result whose
parameters are the operands' types in order. -/
theorem reifies_call (C : Context) (f : Silmaril.Wasm.FuncIdx) (d : DefType)
    (ps rs : Ty (.list .val)) (rt : Silmaril.Wasm.NumType) (hf : C.funcs[f.toNat]? = some d)
    (hd : funcOfDef? d = some (ps, rs))
    (as : List (Reified C)) (hps : ps.toList = as.map fun a => Ty.num a.nt)
    (hrs : rs.toList = [Ty.num rt]) :
    Reifies C (callCode f as) rt (callTerm f as) (callWax f as) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.reifies_call C f d ps rs rt hf hd as hps hrs

/-- **A binary operator on two reified operands of width `t` is reified**, with expression
`binBody o w₁ w₂`. -/
theorem reifies_bin {C : Context} {t : Silmaril.Wasm.IntType} (o : Silmaril.Wasm.IntBinOp)
    {ca cb : List Silmaril.Wasm.Instr} {xa xb : Fold.Term} {wa wb : Wax.Full.Instr Loc}
    (ha : Reifies C ca (.int t) xa wa) (hb : Reifies C cb (.int t) xb wb) :
    Reifies C (ca ++ cb ++ [.intBinOp t o]) (.int t)
      (.node (Fold.head (.intBinOp t o)) 0 [xa, xb] []) (binBody o wa wb) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.reifies_bin o ha hb

/-- **A local of any numeric type is reified**, given only its entry in the context. -/
theorem reifies_local (C : Context) (k : Nat) (hk : k < 2 ^ 32) (nt : Silmaril.Wasm.NumType)
    (h : C.locals[k]? = some ⟨.set, Ty.num nt⟩) :
    Reifies C [.localGet ⟨⟨k, hk⟩⟩] nt (.node (Fold.head (.localGet ⟨⟨k, hk⟩⟩)) 0 [] [])
      (Convert.mk (.get (Convert.ident (Convert.localName k)))) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.reifies_local C k hk nt h

/-- **An integer constant of any type is reified**, in any context. -/
theorem reifies_int (C : Context) (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    Reifies C [.intConst t b] (.int t) (.node (Fold.head (.intConst t b)) 0 [] []) (litWax t b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.reifies_int C t b

/-- A reified body folds to its single tree. -/
theorem fold_reified {C : Context} {code : List Silmaril.Wasm.Instr} {nt : Silmaril.Wasm.NumType}
    {x : Fold.Term} {w : Wax.Full.Instr Loc} (h : Reifies C code nt x w) :
    Fold.foldSeq Stack.oracle ⟨C, [], false⟩ [] code = [(x, 1)] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.fold_body h

/-- A reified body's tree converts to its single statement. -/
theorem forest_reified {C : Context} {code : List Silmaril.Wasm.Instr}
    {nt : Silmaril.Wasm.NumType} {x : Fold.Term} {w : Wax.Full.Instr Loc}
    (h : Reifies C code nt x w) (tys : List Silmaril.Wasm.SubType) (d : Nat) :
    Convert.forest tys d [x] = .ok ([w], []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP.forest_body h tys d

end Silmaril.Wasm.Wax.Full.Decompile.Param
