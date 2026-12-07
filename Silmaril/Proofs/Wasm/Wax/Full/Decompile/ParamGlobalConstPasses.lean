module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstPasses.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstFunc.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstFieldAt.Thms

set_option linter.unusedSimpArgs false

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstPasses

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Lower
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem typeStep (ls : ConstLocs) (st : FieldState) (C : FieldCtx) :
    lowerLocatedRec ⟨.type_ [⟨(⟨"t_0", ls.tyId⟩, (⟨.func ⟨[], [.i32]⟩, none, true, none, none⟩ : SubType)),
        ls.tyEntry⟩], ls.tyField⟩ st C =
      .ok { st with out := st.out ++ [gConstTypesField], prov := st.prov ++ [.leaf C.run] } := by
  rw [lowerLocatedRec, lowerField]
  simp [recType, subType, bind, Except.bind, pure, Except.pure, gConstTypesField]
  with_unfolding_all rfl

theorem funcSkip (ls : ConstLocs) (gl : GReadLocs) (st : FieldState) (C : FieldCtx)
    (hg : C.globalsOnly = true) :
    lowerLocatedRec ⟨.func ⟨"f_0", ls.fnId⟩ (some ⟨"t_0", ls.fnTy⟩) (some ⟨[], [.i32]⟩)
        (none, [gConstGetAt gl]) [exportRunAt ls.attrVal ls.attrSpan], ls.fnField⟩ st C =
      .ok st := by
  rw [lowerLocatedRec, lowerField]
  simp [hg, bind, Except.bind, pure, Except.pure]

theorem globalStep (b : BitVec 32) (ls : ConstLocs) (gl : GReadLocs) (st : FieldState)
    (C : FieldCtx) (hforms : C.opts.collectForms = false)
    (op : Located UnOp) (a ai : Annot) (h hi : Hints) (s1 : Elab.State)
    (hel : ((elabCheckedWith C.cfg ⟨.i32, none⟩ (intLitAt b ls.lo ls.lop ls.li)).run st.env).run {}
      = .ok (typedIntLit b op a ai h hi, s1))
    (hop : op.desc = .neg) (hh : Lower.Hints.isEmpty h = true)
    (hT : Typing.valType? ⟨s1.store, C.info⟩ (typedIntLeaf b a ai h hi) = some .i32) :
    lowerLocatedRec ⟨.global ⟨"g_0", gl.gId⟩ false (some .i32) (intLitAt b ls.lo ls.lop ls.li) [],
        gl.gField⟩ st C =
      .ok { st with
        env := { st.env with globals := st.env.globals ++ [("g_0", false, .i32)] }
        defined := st.defined ++ [(("g_0", false, .i32), C.path)]
        out := st.out ++ [.global (some "g_0") ⟨false, .i32⟩
          [.const (.i32 (Decompile.Literal.intSpelling b))] []]
        prov := st.prov ++ [.leaf C.run] } := by
  rw [lowerLocatedRec]
  exact lowerField_gConstAstAt_global b ls gl _ _ st C hforms op a ai h hi s1 hel hop hh hT

theorem fieldsRec_single (f : Located (ModuleField Loc)) (st : FieldState) (C : FieldCtx) :
    lowerFieldsRec [f] st C = lowerLocatedRec f st C := by
  simp only [lowerFieldsRec, bind, Except.bind]
  cases lowerLocatedRec f st C <;> rfl

theorem fieldsRec_cons_ok (f : Located (ModuleField Loc)) (fs : List (Located (ModuleField Loc)))
    (st st' : FieldState) (C : FieldCtx) (h : lowerLocatedRec f st C = .ok st') :
    lowerFieldsRec (f :: fs) st C = lowerFieldsRec fs st' C := by
  simp only [lowerFieldsRec, bind, Except.bind, h]

/-- The two passes share the steps of the type field and the global field. -/
theorem prefixSteps (b : BitVec 32) (ls : ConstLocs) (gl : GReadLocs) (C : FieldCtx)
    (E : ModuleEnv) (hforms : C.opts.collectForms = false)
    (op : Located UnOp) (a ai : Annot) (h hi : Hints) (s1 : Elab.State)
    (hel : ((elabCheckedWith C.cfg ⟨.i32, none⟩ (intLitAt b ls.lo ls.lop ls.li)).run E).run {}
      = .ok (typedIntLit b op a ai h hi, s1))
    (hop : op.desc = .neg) (hh : Lower.Hints.isEmpty h = true)
    (hT : Typing.valType? ⟨s1.store, C.info⟩ (typedIntLeaf b a ai h hi) = some .i32)
    (rest : List (Located (ModuleField Loc))) :
    lowerFieldsRec ((gConstAstAt b ls gl).take 2 ++ rest) { env := E } C =
      lowerFieldsRec rest (gConstPrefixState b C E) C := by
  let st1 : FieldState := { env := E, out := [gConstTypesField], prov := [.leaf C.run] }
  have h1 : lowerLocatedRec ((gConstAstAt b ls gl)[0]'(by simp [gConstAstAt])) { env := E } C = .ok st1 :=
    typeStep ls _ C
  have h2 : lowerLocatedRec ((gConstAstAt b ls gl)[1]'(by simp [gConstAstAt])) st1 C =
      .ok (gConstPrefixState b C E) :=
    globalStep b ls gl st1 C hforms op a ai h hi s1 hel hop hh hT
  exact (fieldsRec_cons_ok _ _ _ _ C h1).trans (fieldsRec_cons_ok _ _ _ _ C h2)

theorem firstPass (b : BitVec 32) (ls : ConstLocs) (gl : GReadLocs) (C : FieldCtx)
    (E : ModuleEnv) (hforms : C.opts.collectForms = false)
    (op : Located UnOp) (a ai : Annot) (h hi : Hints) (s1 : Elab.State)
    (hel : ((elabCheckedWith C.cfg ⟨.i32, none⟩ (intLitAt b ls.lo ls.lop ls.li)).run E).run {}
      = .ok (typedIntLit b op a ai h hi, s1))
    (hop : op.desc = .neg) (hh : Lower.Hints.isEmpty h = true)
    (hT : Typing.valType? ⟨s1.store, C.info⟩ (typedIntLeaf b a ai h hi) = some .i32) :
    lowerFields { C with globalsOnly := true } (gConstAstAt b ls gl) { env := E } =
      .ok (gConstPrefixState b C E) := by
  have hp := prefixSteps b ls gl { C with globalsOnly := true } E hforms op a ai h hi s1 hel hop
    hh hT [(gConstAstAt b ls gl)[2]'(by simp [gConstAstAt])]
  exact hp.trans ((fieldsRec_single _ _ _).trans (funcSkip ls gl _ _ rfl))

theorem secondPass (b : BitVec 32) (ls : ConstLocs) (gl : GReadLocs) (C : FieldCtx)
    (E : ModuleEnv) (hforms : C.opts.collectForms = false)
    (op : Located UnOp) (a ai : Annot) (h hi : Hints) (s1 : Elab.State)
    (hel : ((elabCheckedWith C.cfg ⟨.i32, none⟩ (intLitAt b ls.lo ls.lop ls.li)).run E).run {}
      = .ok (typedIntLit b op a ai h hi, s1))
    (hop : op.desc = .neg) (hh : Lower.Hints.isEmpty h = true)
    (hT : Typing.valType? ⟨s1.store, C.info⟩ (typedIntLeaf b a ai h hi) = some .i32) :
    lowerFields C (gConstAstAt b ls gl) { env := E } =
      lowerLocatedRec ⟨.func ⟨"f_0", ls.fnId⟩ (some ⟨"t_0", ls.fnTy⟩) (some ⟨[], [.i32]⟩)
        (none, [gConstGetAt gl]) [exportRunAt ls.attrVal ls.attrSpan], ls.fnField⟩
        (gConstPrefixState b C E) C := by
  have hp := prefixSteps b ls gl C E hforms op a ai h hi s1 hel hop hh hT
    [(gConstAstAt b ls gl)[2]'(by simp [gConstAstAt])]
  exact hp.trans (fieldsRec_single _ _ _)

theorem prefix_lookup (b : BitVec 32) (C : FieldCtx) (E : ModuleEnv)
    (hE : E.globals.lookup "g_0" = none) (later : List (String × Bool × ValType)) :
    ((gConstPrefixState b C E).env.globals ++ later).lookup "g_0" = some (false, .i32) := by
  simp [gConstPrefixState, List.lookup_append, hE]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstPasses
