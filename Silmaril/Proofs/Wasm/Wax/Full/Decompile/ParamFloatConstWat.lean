module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatConstWat.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatConstLine.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSpellingReader.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSpellingPrinter.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PreLayout.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FlatLineLex.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncText.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamConstIntParse
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamConstIntReadback
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxFunc
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxContext
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxModule
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeSourceParse
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxLex
public import Silmaril.Wasm.Wax.Full.CoreWat.Defs
import all Init.Data.String.Defs

@[expose] public section

/-! # Proofs: the lowered float-constant module through Wax's printer and back, both widths -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FloatConstWat

open Silmaril Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Formats.SExpEncoding Silmaril.Wasm.Text.Core
open Silmaril.Wasm.Wax.Full.Decompile.Param.FloatConstWat Silmaril.Wasm.Wax.Full.Decompile.Param.FloatConstLine
open OpTreeWaxFunc OpTreeWaxContext OpTreeWaxModule

/-! ## The literal body, in any context -/

theorem not_fn_word (t : FloatType) (b : BitVec t.width) (w : String)
    (hw : Text.ValuesExamples.fnCands t w.toList = []) :
    FloatSpellingPrinter.spelling t b ≠ w := by
  intro h
  exact Text.ValuesExamples.not_fn_of_nil hw b (h ▸ FloatSpellingReader.fn t b)

theorem text_quiet (t : FloatType) (b : BitVec t.width) :
    Quiet (.atom (.sym (FloatSpellingPrinter.spelling t b))) := by
  cases t <;>
  exact .inl ⟨_, rfl, not_fn_word _ b _ (by decide), not_fn_word _ b _ (by decide),
    not_fn_word _ b _ (by decide), not_fn_word _ b _ (by decide), not_fn_word _ b _ (by decide),
    not_fn_word _ b _ (by decide)⟩

theorem lit_expr (I : IdCtx) (t : FloatType) (b : BitVec t.width) :
    (Source.expr? I (floatBodyToks t b)).map Subtype.val = some [.floatConst t b] := by
  unfold Source.expr?
  have hF := OpTreeSourceParse.foldl_ge (floatBodyToks t b) 1
  have hl : (floatBodyToks t b).length = 2 := rfl
  obtain ⟨f', hf'⟩ : ∃ f', (floatBodyToks t b).foldl (fun n x => n + syntaxNodes x + 1) 1 =
      f' + 2 := ⟨(floatBodyToks t b).foldl (fun n x => n + syntaxNodes x + 1) 1 - 2, by omega⟩
  rw [hf', show floatBodyToks t b = .atom (.sym (fconstKw t)) ::
      ([.atom (.sym (FloatSpellingPrinter.spelling t b))] ++ []) from rfl,
    pgroup_step (f' + 1) I (fconstKw t) _ [] _ (by cases t <;> decide)
      (by simpa using plain_fconst I t b [])]
  simp [Source.exprFuel?]

/-! ## The zero-parameter function field -/

/-- The function type `[] → [T]`. -/
def constFT (t : FloatType) : Silmaril.Wasm.FuncType := ⟨[], [.num (.float t)]⟩

/-- The header of the function field. -/
def constFuncHeader (t : FloatType) (body : List SExp) : Source.Header :=
  ⟨some "f_0", [listOf [.atom (.sym "export"), .atom (.str [114, 117, 110])]],
    some (listOf [.atom (.sym "type"), .atom (.id "t_0")]), [],
    [listOf [.atom (.sym "result"), .atom (.sym (fword t))]], [], body⟩

theorem header_c (t : FloatType) (b : BitVec t.width) :
    Source.header? "func" (listOf (floatFuncHead t ++ floatBodyToks t b)) =
      some (constFuncHeader t (floatBodyToks t b)) := by
  rw [Source.header?, toList?_listOf]
  rfl

theorem results_c (I : IdCtx) (t : FloatType) (body : List SExp) :
    (Source.concat? (Source.result? I) (constFuncHeader t body).results).map Subtype.val =
      some [.num (.float t)] := by
  cases t <;> rfl

theorem typeUse_c (I : IdCtx) (ts : List (Option String)) (t : FloatType) (body : List SExp)
    (hT : I.types = some "t_0" :: ts) (hF : functionType? I ⟨0⟩ = some (constFT t)) :
    (Source.typeUse? I (constFuncHeader t body)).map
      (fun tu => (tu.index, tu.parameters, tu.uses)) =
      some (⟨0⟩, [], []) := by
  obtain ⟨⟨_, rs⟩, hrs, rfl⟩ := Option.map_eq_some_iff.mp (results_c I t body)
  have hps : Source.concat? (Source.param? I) (constFuncHeader t body).params =
      some ⟨[], ⟨[], .nil, rfl, by decide⟩⟩ := rfl
  have hi0 : (Source.index? (k := .type_) I.types (.atom (.id "t_0"))).map Subtype.val =
      some ⟨0⟩ := by
    rw [hT]; exact index_t0 ts
  obtain ⟨⟨_, pi⟩, hi, rfl⟩ := Option.map_eq_some_iff.mp hi0
  simp only [Source.typeUse?]
  simp only [hps, hrs]
  simp only [constFuncHeader]
  have hl : Source.list? (listOf [.atom (.sym "type"), .atom (.id "t_0")]) =
      some ⟨[.atom (.sym "type"), .atom (.id "t_0")], rfl⟩ := rfl
  simp only [hl]
  have hok : ({} : IdCtx).Ok := by decide
  simp [hi, hF, constFT, Source.ensure, hok]

theorem exports_c (t : FloatType) (body : List SExp) :
    (Source.exports? (constFuncHeader t body).exports).map Subtype.val = some ["run"] :=
  exports_lit

theorem func_c (I : IdCtx) (ts : List (Option String)) (t : FloatType) (b : BitVec t.width)
    (hT : I.types = some "t_0" :: ts) (hF : functionType? I ⟨0⟩ = some (constFT t))
    (hOk : (I ++ { locals := [] }).Ok) :
    (Source.func? I (listOf (floatFuncHead t ++ floatBodyToks t b))).map Subtype.val =
      some (.func ⟨⟨0⟩, [], [.floatConst t b]⟩ :: selfExports ["run"],
        { funcs := [some "f_0"] }, []) := by
  have hhd := header_c t b
  set xs := floatBodyToks t b with hxs
  obtain ⟨⟨_, pn⟩, hn, rfl⟩ := Option.map_eq_some_iff.mp (exports_c t xs)
  obtain ⟨⟨ti, tp, tus, tsd⟩, htu, htuv⟩ :=
    Option.map_eq_some_iff.mp (typeUse_c I ts t xs hT hF)
  simp only [Prod.mk.injEq] at htuv
  obtain ⟨rfl, rfl, rfl⟩ := htuv
  have hls : Source.concat? (Source.local? I) (constFuncHeader t xs).locals =
      some ⟨[], ⟨[], .nil, rfl, by decide⟩⟩ := rfl
  have hle := lit_expr
    (I ++ { locals := [] ++ List.map Prod.snd ([] : List (Wasm.ValType × Option String)) }) t b
  rw [← hxs] at hle
  obtain ⟨⟨v, pd⟩, hd, hv⟩ := Option.map_eq_some_iff.mp hle
  change v = [.floatConst t b] at hv
  subst v
  have hd' : Source.expr?
      (I ++ { locals := [] ++ List.map Prod.snd ([] : List (Wasm.ValType × Option String)) })
      (constFuncHeader t xs).body = some ⟨[.floatConst t b], pd⟩ := hd
  simp only [Source.func?, hhd, Option.bind_eq_bind, Option.bind_some, hn, htu,
    hls, List.map_nil, List.append_nil, hOk, dite_true]
  have hx' : listOf (floatFuncHead t ++ xs) = Wasm.Text.L (.atom (.sym "func") ::
      (Source.idSyntax (constFuncHeader t xs).name ++ (constFuncHeader t xs).exports ++
        (constFuncHeader t xs).typeSyntax ++ (constFuncHeader t xs).locals ++
        (constFuncHeader t xs).body)) := rfl
  simp only [hd', hx', dite_true, Option.bind, Option.map]
  rfl

theorem inlineImport_c (I : IdCtx) (t : FloatType) (b : BitVec t.width) :
    Source.inlineImportField? I (listOf (floatFuncHead t ++ floatBodyToks t b)) = none := by
  have hh' := header_c t b
  simp only [floatFuncHead, List.cons_append] at hh' ⊢
  simp only [Source.inlineImportField?, toList?_listOf, hh', Option.bind_eq_bind,
    Option.bind_some, constFuncHeader]
  rfl

theorem field_c (I : IdCtx) (ts : List (Option String)) (t : FloatType) (b : BitVec t.width)
    (hT : I.types = some "t_0" :: ts) (hF : functionType? I ⟨0⟩ = some (constFT t))
    (hOk : (I ++ { locals := [] }).Ok) :
    (Source.field? I (listOf (floatFuncHead t ++ floatBodyToks t b))).map Subtype.val =
      some (.func ⟨⟨0⟩, [], [.floatConst t b]⟩ :: selfExports ["run"],
        { funcs := [some "f_0"] }, []) := by
  obtain ⟨p, hp, hpv⟩ := Option.map_eq_some_iff.mp (func_c I ts t b hT hF hOk)
  rw [Source.field?, inlineImport_c I t b, Option.orElse_none, toList?_listOf]
  rw [show floatFuncHead t ++ floatBodyToks t b =
    .atom (.sym "func") :: ((floatFuncHead t).tail ++ floatBodyToks t b) from rfl]
  simp only []
  rw [show (List.cons (.atom (.sym "func")) ((floatFuncHead t).tail ++ floatBodyToks t b)) =
    floatFuncHead t ++ floatBodyToks t b from rfl, hp]
  simpa using hpv

theorem lit_quiet (t : FloatType) (b : BitVec t.width) : ∀ x ∈ floatBodyToks t b, Quiet x := by
  intro x hx
  simp only [floatBodyToks, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact .inl ⟨_, rfl, by cases t <;> decide⟩
  · exact text_quiet t b

theorem header_c_gen (t : FloatType) (xs : List SExp) (hh : ∃ a r, xs = .atom a :: r) :
    Source.header? "func" (listOf (floatFuncHead t ++ xs)) = some (constFuncHeader t xs) := by
  obtain ⟨a, r, rfl⟩ := hh
  rw [Source.header?, toList?_listOf]
  rfl

theorem hint_c_gen (R : IdCtx) (t : FloatType) (xs : List SExp) (hh : ∃ a r, xs = .atom a :: r)
    (hq : ∀ x ∈ xs, Quiet x) :
    Source.fieldHintAt R (listOf (floatFuncHead t ++ xs)) = ({ funcs := [some "f_0"] }, []) := by
  have hh' := header_c_gen t xs hh
  have hq' := hints_quiet R (xs.foldl (fun n x => n + syntaxNodes x + 1) 1) xs hq
  obtain ⟨a, r, rfl⟩ := hh
  simp only [floatFuncHead, List.cons_append] at hh' ⊢
  simp only [Source.fieldHintAt, toList?_listOf, hh']
  have hi : Source.headed "import" (.atom a) = false := rfl
  simp only [Source.signatureHeader, constFuncHeader, Source.syntaxTypeHints, hi, hq',
    Bool.false_eq_true, ite_false, Option.isNone_some, List.nil_append]

theorem hint_c (R : IdCtx) (t : FloatType) (b : BitVec t.width) :
    Source.fieldHintAt R (listOf (floatFuncHead t ++ floatBodyToks t b)) =
      ({ funcs := [some "f_0"] }, []) :=
  hint_c_gen R t _ ⟨_, _, rfl⟩ (lit_quiet t b)

/-! ## The module -/

/-- The context the type field contributes. -/
def constTypeCtx (t : FloatType) : IdCtx :=
  { types := [some "t_0"], fields := [[]], typedefs := [some (funcRec (constFT t), 0)] }

/-- The context both `field?` passes of `module?` use. -/
def constPassCtx (t : FloatType) : IdCtx :=
  IdCtx.concat [constTypeCtx t, { funcs := [some "f_0"] }] ++ implicitCtx []

/-- The two fields. -/
def constFields (t : FloatType) (b : BitVec t.width) : List SExp :=
  [floatTypeTree t, listOf (floatFuncHead t ++ floatBodyToks t b)]

/-- The declarations of the function field. -/
def constFuncDecls (t : FloatType) (b : BitVec t.width) : List Decl :=
  .func ⟨⟨0⟩, [], [.floatConst t b]⟩ :: selfExports ["run"]

/-- The outputs of `field?` on the two fields. -/
def constPassOuts (t : FloatType) (b : BitVec t.width) : List FieldOut :=
  [([.type (funcRec (constFT t))], constTypeCtx t, []),
    (constFuncDecls t b, { funcs := [some "f_0"] }, [])]

theorem field_type_c (I : IdCtx) (t : FloatType) :
    (Source.field? I (floatTypeTree t)).map Subtype.val =
      some ([.type (funcRec (constFT t))], constTypeCtx t, []) := by
  cases t <;> rfl

theorem hint_type_c (R : IdCtx) (t : FloatType) :
    Source.fieldHintAt R (floatTypeTree t) = (constTypeCtx t, []) := by
  cases t <;> rfl

theorem constPassCtx_ok (t : FloatType) : (constPassCtx t).Ok := by
  cases t <;> decide

theorem constPassCtx_locals_ok (t : FloatType) : (constPassCtx t ++ { locals := [] }).Ok := by
  cases t <;> decide

theorem fields_val_c (I : IdCtx) (t : FloatType) (b : BitVec t.width) (fs : List SExp)
    (hI : I = constPassCtx t) (hfs : fs = constFields t b) :
    (Source.mapCertified (Source.field? I) fs).map Subtype.val = some (constPassOuts t b) := by
  subst hI hfs
  exact mapCertified_pair _ _ _ _ _ (field_type_c _ t)
    (field_c (constPassCtx t) [] t b rfl rfl (constPassCtx_locals_ok t))

theorem moduleFields_c (t : FloatType) (b : BitVec t.width) :
    (Source.moduleFields? (floatWaxTree t b)).map Subtype.val = some (constFields t b) := by
  simp only [Source.moduleFields?, floatWaxTree, constFields, toList?_listOf,
    Option.bind_eq_bind, Option.bind_some]
  simp

theorem provisional_c (t : FloatType) (b : BitVec t.width) :
    IdCtx.concat ((List.map (Source.fieldHintAt
        { types := (constFields t b).flatMap Source.rawTypeNames }) (constFields t b)).map
          Prod.fst) ++
      implicitCtx (implicitTypes (IdCtx.concat ((List.map (Source.fieldHintAt
        { types := (constFields t b).flatMap Source.rawTypeNames }) (constFields t b)).map
          Prod.fst)).typedefs
        ((List.map (Source.fieldHintAt
          { types := (constFields t b).flatMap Source.rawTypeNames }) (constFields t b)).flatMap
            Prod.snd)) = constPassCtx t := by
  simp only [constFields, List.map_cons, List.map_nil, hint_type_c, hint_c, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, implicitTypes_nil]
  rfl

theorem refined_c (t : FloatType) (b : BitVec t.width) :
    IdCtx.concat ((constPassOuts t b).map (·.2.1)) ++
      implicitCtx (implicitTypes (IdCtx.concat ((constPassOuts t b).map (·.2.1))).typedefs
        ((constPassOuts t b).flatMap (·.2.2))) = constPassCtx t := rfl

theorem ordered_c (t : FloatType) (b : BitVec t.width) :
    Source.orderedAfter false ((constPassOuts t b).flatMap (·.1)) = true := rfl

theorem startCount_c (t : FloatType) (b : BitVec t.width) :
    startCount ((constPassOuts t b).flatMap (·.1)) ≤ 1 :=
  Nat.le_of_ble_eq_true rfl

theorem module_c (t : FloatType) (b : BitVec t.width) :
    (Source.module? (floatWaxTree t b)).map Subtype.val =
      some (constModule (.num (.float t)) (.floatConst t b)) := by
  obtain ⟨⟨_, hf⟩, hm, hv⟩ := Option.map_eq_some_iff.mp (moduleFields_c t b)
  cases hv
  simp only [Source.module?, hm, Option.bind_eq_bind, Option.bind_some]
  rw [bind_of_val (fields_val_c _ t b _ ?h1 ?f1)]
  case h1 => exact provisional_c t b
  case f1 => rfl
  rw [bind_of_val (fields_val_c _ t b _ ?h2 ?f2)]
  case h2 => exact refined_c t b
  case f2 => rfl
  split
  · split
    · split
      · split
        · rfl
        · exact absurd (startCount_c t b) ‹_›
      · exact absurd (ordered_c t b) ‹_›
    · exact absurd (refined_c t b ▸ constPassCtx_ok t) ‹_›
  · exact absurd (refined_c t b).symm ‹_›

theorem parseCanonical_c (p : CanonicalPolicy) (t : FloatType) (b : BitVec t.width) :
    parseCanonicalWith? p (floatWaxTree t b) = none := by
  unfold parseCanonicalWith? parseModule?
  rw [floatWaxTree, toList?_listOf]
  rfl

theorem parseSupported_c (t : FloatType) (b : BitVec t.width) :
    parseSupported? (floatWaxTree t b) = some (constModule (.num (.float t)) (.floatConst t b)) := by
  unfold parseSupported?
  rw [parseCanonical_c]
  exact module_c t b

/-! ## Pre-layout and layout -/

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Conditions
open Silmaril.Formats.SExpEncoding.Wat

theorem bodyFixed_body (t : FloatType) (b : BitVec t.width) : BodyFixed [.const (fconst t b)] := bodyFixed_const _

theorem noIf (t : FloatType) (b : BitVec t.width) :
    (floatLowered t b).fields.any Wat.hasIfAnnotation = false := by
  simp only [floatLowered, List.any_cons, List.any_nil, (bodyFixed_body t b).ifFree, Bool.or_false]
  rfl

theorem expandChecked (t : FloatType) (b : BitVec t.width) :
    SugarExpand.expandChecked (floatLowered t b) = .ok (floatLowered t b) := by
  have h := bodyFixed_body t b
  simp only [SugarExpand.expandChecked, SugarExpand.check, floatLowered,
    SugarExpand.check.checkFields, SugarExpand.check.checkField, h.check]
  simp only [bind, Except.bind, pure, Except.pure, SugarExpand.expand, List.map_cons,
    List.map_nil, SugarExpand.field, h.sugar]

theorem declareRefs (t : FloatType) (b : BitVec t.width) :
    Resolve.declareRefs (floatLowered t b) = floatLowered t b := by
  simp [Resolve.declareRefs, Resolve.fieldImports, floatTypes, floatLowered, (bodyFixed_body t b).refFree]

theorem aliases (t : FloatType) (b : BitVec t.width) :
    Aliases.expand (floatLowered t b) = .ok (floatLowered t b) := by
  have h := bodyFixed_body t b
  have htf : ∀ ds, Aliases.field ds (.types (floatTypes t)) = .ok [.types (floatTypes t)] := by
    intro ds
    cases t <;> simp [floatTypes, fval, Aliases.field, Aliases.subType, Aliases.funcType, Aliases.valType,
      Aliases.valTypeFuel, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  have htu : ∀ ds, Aliases.typeUse ds (floatTypeUse t) = .ok (floatTypeUse t) := by
    intro ds
    cases t <;> simp [floatTypeUse, fval, Aliases.typeUse, Aliases.funcType, Aliases.valType,
      Aliases.valTypeFuel, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  have hf : ∀ ds, (floatLowered t b).fields.mapM (Aliases.field ds) =
      .ok [[.types (floatTypes t)],
        [.func (some "f_0") (floatTypeUse t) [] [.const (fconst t b)] ["run"] none]] := by
    intro ds
    simp only [floatLowered, List.mapM_cons, List.mapM_nil]
    rw [htf]
    simp only [Aliases.field, htu, h.aliases, List.mapM_nil, bind, Except.bind,
      pure, Except.pure]
  simp only [Aliases.expand, hf, bind, Except.bind, pure, Except.pure]
  rfl

theorem renderModule (t : FloatType) (b : BitVec t.width) :
    Wat.renderModule .plain (floatLowered t b) = .ok (floatWatText t b) := by
  have hflat := renderInstrs_flat 1 floatWords [.const (fconst t b)]
    (by intro i hi; simp only [List.mem_singleton] at hi; subst hi; exact flatAt_fconst 1 (by omega) t b)
  unfold Wat.renderModule
  simp only [noIf t b, Bool.and_false, Bool.false_eq_true, ↓reduceIte, expandChecked t b,
    declareRefs t b, aliases t b, bind, Except.bind, pure, Except.pure]
  unfold Wat.renderInstrs at hflat
  cases hl : Wat.instrsLines 1 [.const (fconst t b)] with
  | error e => rw [hl] at hflat; cases hflat
  | ok ls =>
    rw [hl] at hflat
    simp [floatLowered, Wat.fieldLines, hl, bind, Except.bind, pure, Except.pure,
      List.mapM_cons, List.mapM_nil, Except.map, floatWatText, floatHeaderText,
      floatHeader, String.append_assoc]
    have hj : String.join (List.map (fun l => l.render ++ "\n") ls) =
        lineText 1 t b := by
      have := hflat
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at this
      rw [this]; cases t <;> simp [floatWords, flatText, fconst, fconstKw, lineText]
    rw [hj]
    simp only [lineText, Wat.Line.render, String.append_assoc]
    rfl


/-! ## The production reader on the text -/

open Silmaril.Formats.SExpEncoding.Wat.Render
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex

/-- The header, as lexer pieces. -/
def headerPieces (t : FloatType) : List Piece :=
  let T := Piece.word (fword t)
  [.lp, .word "type", .sp, .word "$t_0", .sp, .lp, .word "func", .sp, .lp, .word "result", .sp, T,
    .rp, .rp, .rp, .nl,
   .lp, .word "func", .sp, .word "$f_0", .sp, .lp, .word "export", .sp, .str "run", .rp, .sp, .lp,
    .word "type", .sp, .word "$t_0", .rp, .sp, .lp, .word "result", .sp, T, .rp, .nl]

theorem headerText_chars (t : FloatType) :
    (floatHeaderText t).toList = charsOf (headerPieces t) := by
  rw [floatHeaderText, toList_join_map]
  cases t
  · have : floatHeader .f32 = [⟨0, "(type $t_0 (func (result f32)))"⟩,
        ⟨0, "(func $f_0 (export \"run\") (type $t_0) (result f32)"⟩] := by decide
    rw [this]; rfl
  · have : floatHeader .f64 = [⟨0, "(type $t_0 (func (result f64)))"⟩,
        ⟨0, "(func $f_0 (export \"run\") (type $t_0) (result f64)"⟩] := by decide
    rw [this]; rfl

/-- The header tokens. -/
def headerToks (t : FloatType) : List Tok :=
  toks (floatTypeTree t) ++ .lp :: elemToks (floatFuncHead t)

theorem header_toks (t : FloatType) : toksOf (headerPieces t) = headerToks t := by
  cases t <;> decide

theorem lex_headerText (t : FloatType) (R : Chars) (ts : List Tok) (N : Nat)
    (hR : ∀ m ≥ N, lexGo .core3 m R = some ts) :
    ∀ m ≥ N + (floatHeaderText t).length,
      lexGo .core3 m ((floatHeaderText t).toList ++ R) = some (headerToks t ++ ts) := by
  intro m hm
  have wh : WF (headerPieces t) = true := by cases t <;> decide
  have := lex_pieces _ wh R ts N hR m
    (by rw [← headerText_chars, String.length_toList]; exact hm)
  rw [headerText_chars, this, header_toks]

theorem proper_typeTree (t : FloatType) : OpTreeWaxLex.Proper (floatTypeTree t) := by
  refine .list ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl)
  · exact .atom _
  · exact .atom _
  · refine .list ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl)
    · exact .atom _
    · exact .list (by simp only [List.mem_cons, List.not_mem_nil, or_false]
                      rintro x (rfl | rfl) <;> exact .atom _)

theorem proper_funcHead (t : FloatType) : ∀ x ∈ floatFuncHead t, OpTreeWaxLex.Proper x := by
  simp only [floatFuncHead, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl | rfl)
  · exact .atom _
  · exact .atom _
  all_goals exact .list (by simp only [List.mem_cons, List.not_mem_nil, or_false]
                            rintro x (rfl | rfl) <;> exact .atom _)

theorem doc_toks (t : FloatType) (xs : List SExp) :
    headerToks t ++ (elemToks xs ++ [.rp]) =
      elemToks [floatTypeTree t, listOf (floatFuncHead t ++ xs)] := by
  simp [headerToks, elemToks, toks_listOf, List.append_assoc]

theorem sexpWatExec (t : FloatType) (b : BitVec t.width) :
    sexpWatExec? .core3 (floatWatText t b) = some (floatWaxTree t b) := by
  unfold sexpWatExec? lexExec?
  have hb : ∀ m ≥ 3 + (lineText 1 t b).length,
      lexGo .core3 m ((lineText 1 t b).toList ++ [')', '\n']) =
        some (elemToks (floatBodyToks t b) ++ [.rp]) :=
    FloatConstLine.lex_fconst 1 (by omega) t b [')', '\n'] [.rp] 3 OneFuncText.lex_close
  have hl := lex_headerText t _ _ _ hb
  have hct : (floatWatText t b).toList = (floatHeaderText t).toList ++
      ((lineText 1 t b).toList ++ [')', '\n']) := by
    simp [floatWatText, String.toList_append, List.append_assoc]
  rw [hct, hl _ (by simp only [List.length_append, String.length_toList, List.length_cons,
      List.length_nil] at *; omega), doc_toks]
  simp only [Option.bind_some, bracketExec?, treesExec?]
  have hp : ∀ x ∈ [floatTypeTree t, listOf (floatFuncHead t ++ floatBodyToks t b)],
      OpTreeWaxLex.Proper x := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl)
    · exact proper_typeTree t
    · refine .list ?_
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact proper_funcHead t x hx
      · simp only [floatBodyToks, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> exact .atom _
  have hgo : ∀ m ≥ 1, treesGo m [] = some ([], []) := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rfl
  have := brackets_elems _ (fun x hx => brackets (hp x hx)) [] [] [] 1 hgo
    ((elemToks [floatTypeTree t, listOf (floatFuncHead t ++ floatBodyToks t b)]).length + 1)
    (by omega)
  simp only [List.append_nil] at this
  rw [this]
  rfl

theorem sexpWatFullExec (t : FloatType) (b : BitVec t.width) :
    sexpWatFullExec? .core3 (floatWatText t b) = some (floatWaxTree t b) :=
  sexpWatFullExec?_of_bytes (sexpWatByteExec?_of_original (sexpWatExec t b))

theorem textCore (t : FloatType) (b : BitVec t.width) :
    CoreWat.textCore (floatWatText t b) = some (constModule (.num (.float t)) (.floatConst t b)) := by
  rw [CoreWat.textCore, sexpWatFullExec, Option.bind_some]
  exact parseSupported_c t b

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FloatConstWat
