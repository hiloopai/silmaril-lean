module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerI64Out.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerLitI64.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerPost.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLowerI64Out

/-! # The `i64` constant template after elaboration: function lowering and post-pass

These are production equations on the located `i64` template, after the elaboration call. They
compose #8926's driver reduction with #8918's typed-literal lowering.

* `lowerFuncWith_i64`: on the typed body `[typedI64Lit b …]`, the template's function lowers to
  `constI64FuncField (intSpelling b)`. Premises (typed input only):
  * `op.desc = .neg`;
  * empty hints `h` (inner node) and `hc` (cast node);
  * the leaf `typedI64Leaf b …` has `valType? = some .i64` under the driver's typing.
* `postPass_i64`: the post-pass on that output adds nothing and reorders nothing.
* `lowerModuleAll_constI64AstAt_of`: production `Lower.lowerModuleAll (constI64AstAt b ls lc) {}`
  returns exactly `constI64Lowered (intSpelling b)`. This holds at any locations and for every
  `b : BitVec 64`, the signed minimum included.

The elaboration facts are explicit premises: the result equation `hE` together with the
premises above. They are the elaboration lane's to supply (87f27c86). No witness predicate is
defined here. Resolve-to-Core and the source pipeline are not claimed.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

theorem lowerFuncWith_i64 (b : BitVec 64) (lfi lft lv lsp : Loc) (store : Elab.Store)
    (op : Located UnOp) (a ai ac : Annot) (h hi hc : Hints) (hop : op.desc = .neg)
    (hh : Lower.Hints.isEmpty h = true) (hhc : Lower.Hints.isEmpty hc = true)
    (hT : Typing.valType?
        ⟨store, { remap := (constI64FieldCtx b).info.remap,
                  structFields := (constI64FieldCtx b).info.structFields }⟩
        (typedI64Leaf b a ai h hi) = some .i64) :
    Lower.lowerFuncWith (constI64FieldCtx b).lanes
      ⟨store, { remap := (constI64FieldCtx b).info.remap,
                structFields := (constI64FieldCtx b).info.structFields }⟩ ⟨"f_0", lfi⟩
      (some ⟨"t_0", lft⟩) (some ⟨[], [.i64]⟩) [typedI64Lit b op a ai ac h hi hc]
      [exportRunAt lv lsp] none = .ok (constI64FuncField (Decompile.Literal.intSpelling b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LowerI64Out.lowerFuncWith_i64 b lfi lft lv lsp store op a
    ai ac h hi hc hop hh hhc hT

theorem postPass_i64 (b : BitVec 64) (s : String) :
    postPassOf (constI64FieldCtx b).info.remap
      { env := constI64Env,
        out := [constI64TypesField (constI64FieldCtx b).info.remap, constI64FuncField s],
        prov := [.leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none) [])],
        provComplete := !([constI64FuncField s].any isModuleIf) } =
      .ok ({ name := none,
             fields := [constI64TypesField (constI64FieldCtx b).info.remap, constI64FuncField s] },
           [.leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none) [])], true, [], []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LowerI64Out.postPass_i64 b s

theorem lowerModuleAll_constI64AstAt_of (b : BitVec 64) (ls : ConstLocs) (lc : Loc)
    (op : Located UnOp) (a ai ac : Annot) (h hi hc : Hints) (store : Elab.Store)
    (hE : Elab.run constI64Env
        (Elab.elabFuncWith (Elab.configWith [("f_0", "t_0", false)] false) [] [.i64]
          [i64LitAt b ls.lo ls.lop ls.li lc] ls.fnField none) =
      .ok ([typedI64Lit b op a ai ac h hi hc], store))
    (hop : op.desc = .neg) (hh : Lower.Hints.isEmpty h = true)
    (hhc : Lower.Hints.isEmpty hc = true)
    (hT : Typing.valType?
        ⟨store, { remap := (constI64FieldCtx b).info.remap,
                  structFields := (constI64FieldCtx b).info.structFields }⟩
        (typedI64Leaf b a ai h hi) = some .i64) :
    Lower.lowerModuleAll (constI64AstAt b ls lc) {} =
      .ok (constI64Lowered (Decompile.Literal.intSpelling b),
        [.leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none) [])], true, [], []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LowerI64Out.lowerModuleAll_constI64AstAt_of b ls lc op a ai
    ac h hi hc store hE hop hh hhc hT

end Silmaril.Wasm.Wax.Full.Decompile.Param
