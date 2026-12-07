module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstInitElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstFieldAt.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstInitElab

@[expose] public section

/-! # Production checked elaboration of the constant global's initializer: theorems

* `elabChecked_intLitAt`: production `elabCheckedWith (configWith fr cd) ⟨.i32, none⟩` on the
  located decompiler literal `intLitAt b lo lop li`, from the empty elaboration state and in any
  environment, returns the typed literal `typedIntLit b ⟨.neg, lop⟩ ⟨#[0], lo⟩ ⟨#[0], li⟩ {} {}`
  on cell `0`, settled to `i32` (`gConstInitState`). It holds for every `b` (both signs), every
  function-reference table `fr` and every `cd`.
  - The registry's three checked lanes decline the literal.
  - The literal is synthesized on a `.number` cell. A negative value goes through `-`, which
    shares the operand's cell.
  - `check` settles that cell to `i32`.
* `valType_typedIntLeaf`: under that store, the literal's `.int` node has value type `i32`, for
  any `TypeInfo`.
* `lowerField_gConstAstAt_global_cfg`: the production `.global` step of `gConstAstAt b ls gl`
  (#8952) with every initializer premise discharged. Its remaining premises are that the field
  context's config is a registry configuration (`C.cfg = configWith fr cd`, which is what
  `lowerModuleAll` builds) and that form collection is off. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Lower

theorem elabChecked_intLitAt (fr : List (String × String × Bool)) (cd : Bool) (b : BitVec 32)
    (lo lop li : Loc) (env : ModuleEnv) :
    ((elabCheckedWith (configWith fr cd) ⟨.i32, none⟩ (intLitAt b lo lop li)).run env).run {} =
      .ok (typedIntLit b ⟨.neg, lop⟩ ⟨#[0], lo⟩ ⟨#[0], li⟩ {} {}, gConstInitState) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstInitElab.checked_intLitAt fr cd b lo lop li env

theorem valType_typedIntLeaf (info : TypeInfo) (b : BitVec 32) (lo li : Loc) :
    Typing.valType? ⟨gConstInitState.store, info⟩ (typedIntLeaf b ⟨#[0], lo⟩ ⟨#[0], li⟩ {} {}) =
      some .i32 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstInitElab.valType_typedIntLeaf info b lo li

theorem lowerField_gConstAstAt_global_cfg (b : BitVec 32) (ls : ConstLocs) (gl : GReadLocs)
    (f : Located (ModuleField Loc)) (l : Loc) (st : FieldState) (C : FieldCtx)
    (fr : List (String × String × Bool)) (cd : Bool) (hcfg : C.cfg = configWith fr cd)
    (hforms : C.opts.collectForms = false) :
    lowerField f l (.global ⟨"g_0", gl.gId⟩ false (some .i32) (intLitAt b ls.lo ls.lop ls.li) [])
        st C =
      .ok { st with
        env := { st.env with globals := st.env.globals ++ [("g_0", false, .i32)] }
        defined := st.defined ++ [(("g_0", false, .i32), C.path)]
        out := st.out ++ [.global (some "g_0") ⟨false, .i32⟩
          [.const (.i32 (Decompile.Literal.intSpelling b))] []]
        prov := st.prov ++ [.leaf C.run] } :=
  lowerField_gConstAstAt_global b ls gl f l st C hforms ⟨.neg, ls.lop⟩ ⟨#[0], ls.lo⟩ ⟨#[0], ls.li⟩
    {} {} gConstInitState (by rw [hcfg]; exact elabChecked_intLitAt fr cd b _ _ _ st.env) rfl rfl
    (valType_typedIntLeaf C.info b _ _)

end Silmaril.Wasm.Wax.Full.Decompile.Param
