module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstIntWat.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PreLayout.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FlatLineLex.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerI64Out.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CompileWatSeam.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64ModuleParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ParseI64.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerI64Out.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64BodyElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriverConst.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ParseString.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Render.Thms

@[expose] public section

/-! # Proofs: Wax's native `.plain` text of the integer-constant module, and `compileWat`

* `noIf`, `expandChecked`, `declareRefs`, `aliases`: the pre-layout passes leave
  `constIntLowered t b` unchanged. The body facts are `PreLayout`'s `bodyFixed_const`, used as is.
  The header obligations are specific to the zero-parameter type field and type use, and are
  closed by `rfl` and `simp`, mirroring `PreLayout`'s two-parameter header lemmas.
* `renderModule`: the layout follows `OneFuncText.renderModule_oneFunc`. The body line is
  `FlatLineLex`'s `renderInstrs_flat` with `flatAt_ctree` at the literal tree.
* `compileWat_render_constI64`, `compileWat_constText`: the shared seam `compileWat_of_parse_lower`,
  with:
  - the located parses `parseString_render_constI64` / `parseString_constText_sameUpToLoc`;
  - condition-freeness (`occModule_*`);
  - the located lowerings: `lowerModuleAll_constI64AstAt_of` with #9248's elaboration, and
    `lowerModule_parse`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstIntWat

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Wax.Full.Target
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Conditions

theorem constI64Lowered_eq (b : BitVec 64) :
    constI64Lowered (Decompile.Literal.intSpelling b) = constIntLowered .i64 b := rfl

theorem constLowered_eq (b : BitVec 32) :
    constLowered (Decompile.Literal.intSpelling b) = constIntLowered .i32 b := rfl

theorem bodyFixed_body (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    BodyFixed [.const (tconst t b)] := bodyFixed_const _

/-! ## Pre-layout: header obligations, then the module -/

theorem noIf (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    (constIntLowered t b).fields.any Wat.hasIfAnnotation = false := by
  simp only [constIntLowered, List.any_cons, List.any_nil, (bodyFixed_body t b).ifFree,
    Bool.or_false]
  rfl

theorem expandChecked (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    SugarExpand.expandChecked (constIntLowered t b) = .ok (constIntLowered t b) := by
  have h := bodyFixed_body t b
  simp only [SugarExpand.expandChecked, SugarExpand.check, constIntLowered,
    SugarExpand.check.checkFields, SugarExpand.check.checkField, h.check]
  simp only [bind, Except.bind, pure, Except.pure, SugarExpand.expand, List.map_cons,
    List.map_nil, SugarExpand.field, h.sugar]

theorem declareRefs (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    Resolve.declareRefs (constIntLowered t b) = constIntLowered t b := by
  simp [Resolve.declareRefs, constIntLowered, Resolve.fieldImports, constTypes,
    (bodyFixed_body t b).refFree]

theorem aliases (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    Aliases.expand (constIntLowered t b) = .ok (constIntLowered t b) := by
  have h := bodyFixed_body t b
  have htf : ∀ ds, Aliases.field ds (.types (constTypes t)) = .ok [.types (constTypes t)] := by
    intro ds
    cases t <;>
      simp [constTypes, Aliases.field, Aliases.subType, Aliases.funcType, Aliases.valType,
        Aliases.valTypeFuel, tval, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  have htu : ∀ ds, Aliases.typeUse ds (constTypeUse t) = .ok (constTypeUse t) := by
    intro ds
    cases t <;>
      simp [constTypeUse, Aliases.typeUse, Aliases.funcType, Aliases.valType,
        Aliases.valTypeFuel, tval, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  have hf : ∀ ds, (constIntLowered t b).fields.mapM (Aliases.field ds) =
      .ok [[.types (constTypes t)],
        [.func (some "f_0") (constTypeUse t) [] [.const (tconst t b)] ["run"] none]] := by
    intro ds
    simp only [constIntLowered, List.mapM_cons, List.mapM_nil]
    rw [htf]
    simp only [Aliases.field, htu, h.aliases, List.mapM_nil, bind, Except.bind,
      pure, Except.pure]
  simp only [Aliases.expand, hf, bind, Except.bind, pure, Except.pure]
  rfl

/-! ## The layout -/

theorem renderModule (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    Wat.renderModule .plain (constIntLowered t b) = .ok (constWatText t b) := by
  have hflat := renderInstrs_flat 1 straightWords [.const (tconst t b)]
    (flatAt_ctree 1 (by omega) (CTree.lit b))
  unfold Wat.renderModule
  simp only [noIf t b, Bool.and_false, Bool.false_eq_true, ↓reduceIte, expandChecked t b,
    declareRefs t b, aliases t b, bind, Except.bind, pure, Except.pure]
  unfold Wat.renderInstrs at hflat
  cases hl : Wat.instrsLines 1 [.const (tconst t b)] with
  | error e => rw [hl] at hflat; cases hflat
  | ok ls =>
    rw [hl] at hflat
    simp [constIntLowered, Wat.fieldLines, hl, bind, Except.bind, pure, Except.pure,
      List.mapM_cons, List.mapM_nil, Except.map, constWatText, constHeaderText, constHeader,
      String.append_assoc]
    have hj : String.join (List.map (fun l => l.render ++ "\n") ls) =
        flatBodyText [Instr.const (tconst t b)] := by
      have := hflat
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at this
      rw [this]; rfl
    rw [hj]
    rfl

/-! ## Production `compileWat` -/

theorem occModule_constModuleAst_i64 (b : BitVec 64) :
    occModule (constModuleAst .i64 (Convert.intLit .i64 b)) = [] := by
  simp [constModuleAst, Convert.intLit, Convert.L, Located.noLoc, occModule, occLocatedFields,
    occLocatedField, occField, occInstrs, occAttrs, occAttr, Convert.stringAttr, occOptInstr,
    Convert.mk, Instr.noLoc, Instr.ofDesc, occInstr, occDesc]
  split <;> simp [occInstr, occDesc]

theorem occModule_constAst (b : BitVec 32) : occModule (constAst b) = [] := by
  simp [constAst, Convert.intLit, Convert.L, Located.noLoc, occModule, occLocatedFields,
    occLocatedField, occField, occInstrs, occAttrs, occAttr, Convert.stringAttr, occOptInstr,
    Convert.mk, Instr.noLoc, Instr.ofDesc, occInstr, occDesc]
  split <;> simp [occInstr, occDesc]

theorem lowerModule_constI64AstAt (b : BitVec 64) (ls : ConstLocs) (lc : Loc) :
    Lower.lowerModule (constI64AstAt b ls lc) = .ok (constI64Lowered (Literal.intSpelling b)) := by
  unfold Lower.lowerModule Lower.lowerModuleProv
  rw [lowerModuleAll_constI64AstAt_of b ls lc ⟨.neg, ls.lop⟩ ⟨#[1], ls.lo⟩ ⟨#[1], ls.li⟩
    ⟨#[2], lc⟩ {} {} {} constI64ElabFinalStore
    (elabFuncWith_constI64 _ constI64Env b ls.lo ls.lop ls.li lc ls.fnField) rfl rfl rfl
    (constI64_valType_leaf b ls.lo ls.li _)]
  rfl

theorem compileWat_render_constI64 (b : BitVec 64) :
    ∃ s, Render.render (constModuleAst .i64 (Convert.intLit .i64 b)) = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 = .ok (constWatText .i64 b) := by
  obtain ⟨s, p, hr, hp, hrel⟩ := parseString_render_constI64 b
  have hsame : SameUpToLoc p (constModuleAst .i64 (Convert.intLit .i64 b)) :=
    (sameUpToLoc_iff Loc.dummy).mpr (by rw [← hrel, relocModule_relocModule])
  obtain ⟨ls, lc, rfl⟩ := constI64AstAt_of_sameUpToLoc b hsame
  refine ⟨s, hr, ?_⟩
  rw [compileWat_of_parse_lower hp
    (openConds_of_sameUpToLoc hsame (occModule_constModuleAst_i64 b))
    (lowerModule_constI64AstAt b ls lc), constI64Lowered_eq]
  erw [renderModule .i64 b]
  rfl

theorem compileWat_constText (b : BitVec 32) :
    Pipeline.compileWat {} .plain (constText b).toUTF8 = .ok (constWatText .i32 b) := by
  obtain ⟨p, hp, hsame⟩ := parseString_constText_sameUpToLoc b
  rw [compileWat_of_parse_lower hp (openConds_of_sameUpToLoc hsame (occModule_constAst b))
    (lowerModule_parse b p hp), constLowered_eq]
  erw [renderModule .i32 b]
  rfl

theorem flatBodyText_const (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    flatBodyText [.const (tconst t b)] =
      "  " ++ flatText (straightWords (.const (tconst t b))) ++ "\n" := by
  simp [flatBodyText, Wat.Line.render]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstIntWat
