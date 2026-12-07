module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstField.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.GlobalStep.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerLit.Thms

@[expose] public section

/-! # The lowering step of the `i32` constant global's field: theorems

`lowerField_gConstGlobal`: suppose production checked elaboration of the initializer against
`i32` returns the typed decompiler literal `typedIntLit b op a ai h hi` (a `-` node for a
negative value), whose `.int` node is typed `i32`, and `Check.constant` accepts it. Then the
production `.global` step emits `i32.const <intSpelling b>` as the global's code, for every `b`.
The name, the initializer's source locations and the field context are arbitrary, so the
statement applies to a parsed module.

The elaboration result, the typing of its `.int` node and `Check.constant` are premises. The
standalone resolve and the lowered module target belong to the resolver lane (#8929). -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Lower

theorem lowerField_gConstGlobal (b : BitVec 32) (f : Located (ModuleField Loc)) (l : Loc)
    (n : Ident) (init : Instr Loc) (st : FieldState) (C : FieldCtx)
    (hcond : C.opts.owners = none ∨ Conditions.instrItems init = [])
    (hforms : C.opts.collectForms = false)
    (op : Located UnOp) (a ai : Annot) (h hi : Hints) (s1 : Elab.State)
    (hel : ((elabCheckedWith C.cfg ⟨.i32, none⟩ init).run st.env).run {} =
      .ok (typedIntLit b op a ai h hi, s1))
    (hop : op.desc = .neg) (hh : Lower.Hints.isEmpty h = true)
    (hT : Typing.valType? ⟨s1.store, C.info⟩ (typedIntLeaf b a ai h hi) = some .i32)
    (hconst : Check.constant ⟨s1.store, {}⟩ (st.env.globals.map fun (g, m, _) => (g, m))
      (typedIntLit b op a ai h hi) = .ok ()) :
    lowerField f l (.global n false (some .i32) init []) st C =
      .ok { st with
        env := { st.env with globals := st.env.globals ++ [(n.desc, false, .i32)] }
        defined := st.defined ++ [((n.desc, false, .i32), C.path)]
        out := st.out ++ [.global (some n.desc) (globalType C.info.remap false .i32)
          [.const (.i32 (Decompile.Literal.intSpelling b))] []]
        prov := st.prov ++ [.leaf C.run] } :=
  GlobalStep.lowerField_global_i32 f l n false init st C hcond hforms _ s1 hel hconst _ _
    (lowerWith_typedIntLit C.lanes _ {} b op a ai h hi hop hh hT)

end Silmaril.Wasm.Wax.Full.Decompile.Param
