module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstFieldAt.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstField.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Check.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstResolve.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstFieldAt

@[expose] public section

/-! # The located constant global's field step: theorems

* `constant_typedIntLit`: production `Check.constant` accepts the typed decompiler literal
  `typedIntLit b op a ai h hi` for every `b`, any typing and any globals, when `op` is `-`.
  The non-negative case is `Check.constant_int`, and the negative one is
  `Check.constant_neg_int`.
* `lowerField_gConstAstAt_global`: the production `.global` step on the global field of
  `gConstAstAt b ls gl`, for every `b` and independent locations `ls` and `gl`. It emits
  `.global (some "g_0") ⟨false, .i32⟩ [.const (.i32 (intSpelling b))] []`, which is the global
  field of `gConstLowered (intSpelling b)` (#8938).

**Remaining premises, all about elaboration:** checked elaboration of the initializer returns
`typedIntLit b op a ai h hi` with `op` a `-`, and the literal's `.int` node is typed `i32`.
`hforms` excludes conditional-alias form collection. There is no `Check.constant` premise. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Lower

theorem constant_typedIntLit (t : Typing) (globals : List (String × Bool)) (b : BitVec 32)
    (op : Located UnOp) (a ai : Annot) (h hi : Hints) (hop : op.desc = .neg) :
    Check.constant t globals (typedIntLit b op a ai h hi) = .ok () := by
  unfold typedIntLit typedIntLeaf
  split <;> simp [Check.constant_int, Check.constant_neg_int, hop]

theorem instrItems_intLitAt (b : BitVec 32) (lo lop li : Loc) :
    Conditions.instrItems (intLitAt b lo lop li) = [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstFieldAt.instrItems_intLitAt b lo lop li

theorem lowerField_gConstAstAt_global (b : BitVec 32) (ls : ConstLocs) (gl : GReadLocs)
    (f : Located (ModuleField Loc)) (l : Loc) (st : FieldState) (C : FieldCtx)
    (hforms : C.opts.collectForms = false)
    (op : Located UnOp) (a ai : Annot) (h hi : Hints) (s1 : Elab.State)
    (hel : ((elabCheckedWith C.cfg ⟨.i32, none⟩ (intLitAt b ls.lo ls.lop ls.li)).run st.env).run {}
      = .ok (typedIntLit b op a ai h hi, s1))
    (hop : op.desc = .neg) (hh : Lower.Hints.isEmpty h = true)
    (hT : Typing.valType? ⟨s1.store, C.info⟩ (typedIntLeaf b a ai h hi) = some .i32) :
    lowerField f l (.global ⟨"g_0", gl.gId⟩ false (some .i32) (intLitAt b ls.lo ls.lop ls.li) [])
        st C =
      .ok { st with
        env := { st.env with globals := st.env.globals ++ [("g_0", false, .i32)] }
        defined := st.defined ++ [(("g_0", false, .i32), C.path)]
        out := st.out ++ [.global (some "g_0") ⟨false, .i32⟩
          [.const (.i32 (Decompile.Literal.intSpelling b))] []]
        prov := st.prov ++ [.leaf C.run] } :=
  lowerField_gConstGlobal b f l ⟨"g_0", gl.gId⟩ _ st C (.inr (instrItems_intLitAt b _ _ _)) hforms
    op a ai h hi s1 hel hop hh hT (constant_typedIntLit _ _ b op a ai h hi hop)

/-- The emitted field is the global field of the lowered target `gConstLowered` (#8938). -/
theorem gConstLowered_global_field (s : String) :
    (gConstLowered s).fields[1]? = some (.global (some "g_0") ⟨false, .i32⟩ [.const (.i32 s)] []) :=
  rfl

end Silmaril.Wasm.Wax.Full.Decompile.Param
