module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32WatReadback.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumFinite.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumZero.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumNonfinite.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstIntReadback.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamConstIntParse
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxFunc
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxContext
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxModule
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeSourceParse
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamConstIntReadback
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamF32Wat
public import Silmaril.Wasm.Wax.Full.CoreWat.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32Wat.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32BytesSource.Thms
import all Init.Data.String.Defs
import all Init.Data.Repr

@[expose] public section

/-! # Proofs: Wax's native `f32` constant text reads back through `CoreWat.textCore` -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F32WatReadback

open Silmaril Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Formats.SExpEncoding Silmaril.Wasm.Text.Core
open Silmaril.Wasm.Wax.Full.Decompile.Param.F32WatReadback Silmaril.Wasm.Wax.Full.Decompile.Param.F32ModuleLower
open OpTreeWaxFunc OpTreeWaxContext OpTreeWaxModule

/-! ## The text relation and the float reader -/

theorem fn_f32Text (b : BitVec 32) : Text.FN .f32 (f32Text b).toList b := by
  have hb : b.toNat < 2 ^ 32 := b.isLt
  by_cases h255 : b.toNat / 2 ^ 23 % 2 ^ 8 = 255
  · exact fn_nonfinite .f32 b h255
  · by_cases hz : b.toNat % 2 ^ (8 + 23) = 0
    · exact fn_zero .f32 b hz
    · refine fn_finite .f32 b ?_ ?_
      · change b.toNat / 2 ^ 23 % 2 ^ 8 ≠ 2 ^ 8 - 1; omega
      · change b.toNat / 2 ^ 23 % 2 ^ 8 ≠ 0 ∨ b.toNat % 2 ^ 23 ≠ 0
        norm_num at hz ⊢; omega

theorem fnCands_head_of {t : FloatType} {s : String} {b : BitVec t.width} (h : Text.FN t s.toList b) :
    (Text.ValuesExamples.fnCands t s.toList).head? = some b := by
  have hm := Text.ValuesExamples.fn_iff.mp h
  have hu : ∀ x ∈ Text.ValuesExamples.fnCands t s.toList, x = b :=
    fun x hx => fn_functional (Text.ValuesExamples.fn_iff.mpr hx) h
  generalize Text.ValuesExamples.fnCands t s.toList = l at hm hu ⊢
  cases l with
  | nil => simp at hm
  | cons x xs => simp [hu x List.mem_cons_self]

theorem float_of_fn {t : FloatType} {s : String} {b : BitVec t.width} (h : Text.FN t s.toList b) :
    (Source.float? t (.atom (.sym s))).map Subtype.val = some b := by
  have hh := fnCands_head_of h
  have hm : b ∈ Text.ValuesExamples.fnCands t s.toList := Text.ValuesExamples.fn_iff.mp h
  simp [Source.float?, hh, hm]

theorem float_f32Text (b : BitVec 32) :
    (Source.float? .f32 (.atom (.sym (f32Text b)))).map Subtype.val = some b :=
  float_of_fn (fn_f32Text b)

/-! ## The literal body, in any context -/

theorem plain_f32 (I : IdCtx) (b : BitVec 32) (rest : List Text.SExp) :
    ((Source.plain? I (.atom (.sym "f32.const") :: .atom (.sym (f32Text b)) :: rest)).map
      fun p => (p.instruction, p.rest)) = some (.floatConst .f32 b, rest) := by
  obtain ⟨⟨v, pb⟩, hb, hv⟩ := Option.map_eq_some_iff.mp (float_f32Text b)
  change v = b at hv
  subst v
  have e : Source.plain? I (.atom (.sym "f32.const") :: .atom (.sym (f32Text b)) :: rest) =
      (Source.float? .f32 (.atom (.sym (f32Text b)))).bind fun c =>
        some ⟨[.atom (.sym "f32.const"), .atom (.sym (f32Text b))], rest,
          .floatConst .f32 c.1, rfl, .f32Const c.2⟩ := rfl
  rw [e, hb]
  rfl

theorem not_fn_word (b : BitVec 32) (w : String)
    (hw : Text.ValuesExamples.fnCands .f32 w.toList = []) : f32Text b ≠ w := by
  intro h
  exact Text.ValuesExamples.not_fn_of_nil hw b (h ▸ fn_f32Text b)

theorem text_quiet (b : BitVec 32) : Quiet (.atom (.sym (f32Text b))) :=
  .inl ⟨_, rfl, not_fn_word b _ (by decide), not_fn_word b _ (by decide),
    not_fn_word b _ (by decide), not_fn_word b _ (by decide), not_fn_word b _ (by decide),
    not_fn_word b _ (by decide)⟩

theorem lit_expr (I : IdCtx) (b : BitVec 32) :
    (Source.expr? I (constF32BodyToks b)).map Subtype.val = some [.floatConst .f32 b] := by
  unfold Source.expr?
  have hF := OpTreeSourceParse.foldl_ge (constF32BodyToks b) 1
  have hl : (constF32BodyToks b).length = 2 := rfl
  obtain ⟨f', hf'⟩ : ∃ f', (constF32BodyToks b).foldl (fun n x => n + syntaxNodes x + 1) 1 =
      f' + 2 := ⟨(constF32BodyToks b).foldl (fun n x => n + syntaxNodes x + 1) 1 - 2, by omega⟩
  rw [hf', show constF32BodyToks b = .atom (.sym "f32.const") ::
      ([.atom (.sym (f32Text b))] ++ []) from rfl,
    pgroup_step (f' + 1) I "f32.const" _ [] _ (by decide) (by simpa using plain_f32 I b [])]
  simp [Source.exprFuel?]


/-! ## The literal body, in any context -/

/-! ## The zero-parameter function field -/

/-- The function type `[] → [T]`. -/
def constFT : Silmaril.Wasm.FuncType := ⟨[], [.num (.float .f32)]⟩

/-- The header of the function field. -/
def constFuncHeader (body : List SExp) : Source.Header :=
  ⟨some "f_0", [listOf [.atom (.sym "export"), .atom (.str [114, 117, 110])]],
    some (listOf [.atom (.sym "type"), .atom (.id "t_0")]), [],
    [listOf [.atom (.sym "result"), .atom (.sym ("f32"))]], [], body⟩

theorem header_c (b : BitVec 32) :
    Source.header? "func" (listOf (constF32FuncHead ++ constF32BodyToks b)) =
      some (constFuncHeader (constF32BodyToks b)) := by
  rw [Source.header?, toList?_listOf]
  rfl

theorem results_c (I : IdCtx) (body : List SExp) :
    (Source.concat? (Source.result? I) (constFuncHeader body).results).map Subtype.val =
      some [.num (.float .f32)] := by
  rfl

theorem typeUse_c (I : IdCtx) (ts : List (Option String)) (body : List SExp)
    (hT : I.types = some "t_0" :: ts) (hF : functionType? I ⟨0⟩ = some (constFT)) :
    (Source.typeUse? I (constFuncHeader body)).map
      (fun tu => (tu.index, tu.parameters, tu.uses)) =
      some (⟨0⟩, [], []) := by
  obtain ⟨⟨_, rs⟩, hrs, rfl⟩ := Option.map_eq_some_iff.mp (results_c I body)
  have hps : Source.concat? (Source.param? I) (constFuncHeader body).params =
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

theorem exports_c (body : List SExp) :
    (Source.exports? (constFuncHeader body).exports).map Subtype.val = some ["run"] :=
  exports_lit

theorem func_c (I : IdCtx) (ts : List (Option String)) (b : BitVec 32)
    (hT : I.types = some "t_0" :: ts) (hF : functionType? I ⟨0⟩ = some (constFT))
    (hOk : (I ++ { locals := [] }).Ok) :
    (Source.func? I (listOf (constF32FuncHead ++ constF32BodyToks b))).map Subtype.val =
      some (.func ⟨⟨0⟩, [], [.floatConst .f32 b]⟩ :: selfExports ["run"],
        { funcs := [some "f_0"] }, []) := by
  have hhd := header_c b
  set xs := constF32BodyToks b with hxs
  obtain ⟨⟨_, pn⟩, hn, rfl⟩ := Option.map_eq_some_iff.mp (exports_c xs)
  obtain ⟨⟨ti, tp, tus, tsd⟩, htu, htuv⟩ :=
    Option.map_eq_some_iff.mp (typeUse_c I ts xs hT hF)
  simp only [Prod.mk.injEq] at htuv
  obtain ⟨rfl, rfl, rfl⟩ := htuv
  have hls : Source.concat? (Source.local? I) (constFuncHeader xs).locals =
      some ⟨[], ⟨[], .nil, rfl, by decide⟩⟩ := rfl
  have hle := lit_expr
    (I ++ { locals := [] ++ List.map Prod.snd ([] : List (Wasm.ValType × Option String)) }) b
  rw [← hxs] at hle
  obtain ⟨⟨v, pd⟩, hd, hv⟩ := Option.map_eq_some_iff.mp hle
  change v = [.floatConst .f32 b] at hv
  subst v
  have hd' : Source.expr?
      (I ++ { locals := [] ++ List.map Prod.snd ([] : List (Wasm.ValType × Option String)) })
      (constFuncHeader xs).body = some ⟨[.floatConst .f32 b], pd⟩ := hd
  simp only [Source.func?, hhd, Option.bind_eq_bind, Option.bind_some, hn, htu,
    hls, List.map_nil, List.append_nil, hOk, dite_true]
  have hx' : listOf (constF32FuncHead ++ xs) = Wasm.Text.L (.atom (.sym "func") ::
      (Source.idSyntax (constFuncHeader xs).name ++ (constFuncHeader xs).exports ++
        (constFuncHeader xs).typeSyntax ++ (constFuncHeader xs).locals ++
        (constFuncHeader xs).body)) := rfl
  simp only [hd', hx', dite_true, Option.bind, Option.map]
  rfl

theorem inlineImport_c (I : IdCtx) (b : BitVec 32) :
    Source.inlineImportField? I (listOf (constF32FuncHead ++ constF32BodyToks b)) = none := by
  have hh' := header_c b
  simp only [constF32FuncHead, List.cons_append] at hh' ⊢
  simp only [Source.inlineImportField?, toList?_listOf, hh', Option.bind_eq_bind,
    Option.bind_some, constFuncHeader]
  rfl

theorem field_c (I : IdCtx) (ts : List (Option String)) (b : BitVec 32)
    (hT : I.types = some "t_0" :: ts) (hF : functionType? I ⟨0⟩ = some (constFT))
    (hOk : (I ++ { locals := [] }).Ok) :
    (Source.field? I (listOf (constF32FuncHead ++ constF32BodyToks b))).map Subtype.val =
      some (.func ⟨⟨0⟩, [], [.floatConst .f32 b]⟩ :: selfExports ["run"],
        { funcs := [some "f_0"] }, []) := by
  obtain ⟨p, hp, hpv⟩ := Option.map_eq_some_iff.mp (func_c I ts b hT hF hOk)
  rw [Source.field?, inlineImport_c I b, Option.orElse_none, toList?_listOf]
  rw [show constF32FuncHead ++ constF32BodyToks b =
    .atom (.sym "func") :: ((constF32FuncHead).tail ++ constF32BodyToks b) from rfl]
  simp only []
  rw [show (List.cons (.atom (.sym "func")) ((constF32FuncHead).tail ++ constF32BodyToks b)) =
    constF32FuncHead ++ constF32BodyToks b from rfl, hp]
  simpa using hpv

theorem lit_quiet (b : BitVec 32) : ∀ x ∈ constF32BodyToks b, Quiet x := by
  intro x hx
  simp only [constF32BodyToks, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact .inl ⟨_, rfl, by decide⟩
  · exact text_quiet b

theorem header_c_gen (xs : List SExp) (hh : ∃ a r, xs = .atom a :: r) :
    Source.header? "func" (listOf (constF32FuncHead ++ xs)) = some (constFuncHeader xs) := by
  obtain ⟨a, r, rfl⟩ := hh
  rw [Source.header?, toList?_listOf]
  rfl

theorem hint_c_gen (R : IdCtx) (xs : List SExp) (hh : ∃ a r, xs = .atom a :: r)
    (hq : ∀ x ∈ xs, Quiet x) :
    Source.fieldHintAt R (listOf (constF32FuncHead ++ xs)) = ({ funcs := [some "f_0"] }, []) := by
  have hh' := header_c_gen xs hh
  have hq' := hints_quiet R (xs.foldl (fun n x => n + syntaxNodes x + 1) 1) xs hq
  obtain ⟨a, r, rfl⟩ := hh
  simp only [constF32FuncHead, List.cons_append] at hh' ⊢
  simp only [Source.fieldHintAt, toList?_listOf, hh']
  have hi : Source.headed "import" (.atom a) = false := rfl
  simp only [Source.signatureHeader, constFuncHeader, Source.syntaxTypeHints, hi, hq',
    Bool.false_eq_true, ite_false, Option.isNone_some, List.nil_append]

theorem hint_c (R : IdCtx) (b : BitVec 32) :
    Source.fieldHintAt R (listOf (constF32FuncHead ++ constF32BodyToks b)) =
      ({ funcs := [some "f_0"] }, []) :=
  hint_c_gen R _ ⟨_, _, rfl⟩ (lit_quiet b)

/-! ## The module -/

/-- The context the type field contributes. -/
def constTypeCtx : IdCtx :=
  { types := [some "t_0"], fields := [[]], typedefs := [some (funcRec (constFT), 0)] }

/-- The context both `field?` passes of `module?` use. -/
def constPassCtx : IdCtx :=
  IdCtx.concat [constTypeCtx, { funcs := [some "f_0"] }] ++ implicitCtx []

/-- The two fields. -/
def constFields (b : BitVec 32) : List SExp :=
  [constF32TypeTree, listOf (constF32FuncHead ++ constF32BodyToks b)]

/-- The declarations of the function field. -/
def constFuncDecls (b : BitVec 32) : List Decl :=
  .func ⟨⟨0⟩, [], [.floatConst .f32 b]⟩ :: selfExports ["run"]

/-- The outputs of `field?` on the two fields. -/
def constPassOuts (b : BitVec 32) : List FieldOut :=
  [([.type (funcRec (constFT))], constTypeCtx, []),
    (constFuncDecls b, { funcs := [some "f_0"] }, [])]

theorem field_type_c (I : IdCtx) :
    (Source.field? I (constF32TypeTree)).map Subtype.val =
      some ([.type (funcRec (constFT))], constTypeCtx, []) := by
  rfl

theorem hint_type_c (R : IdCtx) :
    Source.fieldHintAt R (constF32TypeTree) = (constTypeCtx, []) := by
  rfl

theorem constPassCtx_ok : (constPassCtx).Ok := by
  decide

theorem constPassCtx_locals_ok : (constPassCtx ++ { locals := [] }).Ok := by
  decide

theorem fields_val_c (I : IdCtx) (b : BitVec 32) (fs : List SExp)
    (hI : I = constPassCtx) (hfs : fs = constFields b) :
    (Source.mapCertified (Source.field? I) fs).map Subtype.val = some (constPassOuts b) := by
  subst hI hfs
  exact mapCertified_pair _ _ _ _ _ (field_type_c _)
    (field_c constPassCtx [] b rfl rfl constPassCtx_locals_ok)

theorem moduleFields_c (b : BitVec 32) :
    (Source.moduleFields? (constF32WaxTree b)).map Subtype.val = some (constFields b) := by
  simp only [Source.moduleFields?, constF32WaxTree, constFields, toList?_listOf,
    Option.bind_eq_bind, Option.bind_some]
  simp

theorem provisional_c (b : BitVec 32) :
    IdCtx.concat ((List.map (Source.fieldHintAt
        { types := (constFields b).flatMap Source.rawTypeNames }) (constFields b)).map
          Prod.fst) ++
      implicitCtx (implicitTypes (IdCtx.concat ((List.map (Source.fieldHintAt
        { types := (constFields b).flatMap Source.rawTypeNames }) (constFields b)).map
          Prod.fst)).typedefs
        ((List.map (Source.fieldHintAt
          { types := (constFields b).flatMap Source.rawTypeNames }) (constFields b)).flatMap
            Prod.snd)) = constPassCtx := by
  simp only [constFields, List.map_cons, List.map_nil, hint_type_c, hint_c, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, implicitTypes_nil]
  rfl

theorem refined_c (b : BitVec 32) :
    IdCtx.concat ((constPassOuts b).map (·.2.1)) ++
      implicitCtx (implicitTypes (IdCtx.concat ((constPassOuts b).map (·.2.1))).typedefs
        ((constPassOuts b).flatMap (·.2.2))) = constPassCtx := rfl

theorem ordered_c (b : BitVec 32) :
    Source.orderedAfter false ((constPassOuts b).flatMap (·.1)) = true := rfl

theorem startCount_c (b : BitVec 32) :
    startCount ((constPassOuts b).flatMap (·.1)) ≤ 1 :=
  Nat.le_of_ble_eq_true rfl

theorem module_c (b : BitVec 32) :
    (Source.module? (constF32WaxTree b)).map Subtype.val =
      some (constModule (.num (.float .f32)) (.floatConst .f32 b)) := by
  obtain ⟨⟨_, hf⟩, hm, hv⟩ := Option.map_eq_some_iff.mp (moduleFields_c b)
  cases hv
  simp only [Source.module?, hm, Option.bind_eq_bind, Option.bind_some]
  rw [bind_of_val (fields_val_c _ b _ ?h1 ?f1)]
  case h1 => exact provisional_c b
  case f1 => rfl
  rw [bind_of_val (fields_val_c _ b _ ?h2 ?f2)]
  case h2 => exact refined_c b
  case f2 => rfl
  split
  · split
    · split
      · split
        · rfl
        · exact absurd (startCount_c b) ‹_›
      · exact absurd (ordered_c b) ‹_›
    · exact absurd (refined_c b ▸ constPassCtx_ok) ‹_›
  · exact absurd (refined_c b).symm ‹_›

theorem parseCanonical_c (p : CanonicalPolicy) (b : BitVec 32) :
    parseCanonicalWith? p (constF32WaxTree b) = none := by
  unfold parseCanonicalWith? parseModule?
  rw [constF32WaxTree, toList?_listOf]
  rfl

theorem parseSupported_c (b : BitVec 32) :
    parseSupported? (constF32WaxTree b) = some (constModule (.num (.float .f32)) (.floatConst .f32 b)) := by
  unfold parseSupported?
  rw [parseCanonical_c]
  exact module_c b


/-! ## The production reader on the text -/

open Silmaril.Formats.SExpEncoding.Wat Silmaril.Formats.SExpEncoding.Wat.Render
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex
open Silmaril.Wasm.Wax.Full.Decompile.Param.F32Wat

/-- The zero-parameter `f32` header, as lexer pieces. -/
def constF32HeaderPieces : List Piece :=
  let T := Piece.word "f32"
  [.lp, .word "type", .sp, .word "$t_0", .sp, .lp, .word "func", .sp, .lp, .word "result", .sp, T,
    .rp, .rp, .rp, .nl,
   .lp, .word "func", .sp, .word "$f_0", .sp, .lp, .word "export", .sp, .str "run", .rp, .sp, .lp,
    .word "type", .sp, .word "$t_0", .rp, .sp, .lp, .word "result", .sp, T, .rp, .nl]

theorem constF32Header_eq : constF32Header =
    [⟨0, "(type $t_0 (func (result f32)))"⟩,
     ⟨0, "(func $f_0 (export \"run\") (type $t_0) (result f32)"⟩] := by decide

theorem constF32HeaderText_chars :
    constF32HeaderText.toList = charsOf constF32HeaderPieces := by
  rw [constF32HeaderText, toList_join_map, constF32Header_eq]; rfl

/-- The header tokens. -/
def constF32HeaderToks : List Tok :=
  toks constF32TypeTree ++ .lp :: elemToks constF32FuncHead

theorem constF32Header_toks : toksOf constF32HeaderPieces = constF32HeaderToks := by decide

theorem lex_constF32HeaderText (R : Chars) (ts : List Tok) (N : Nat)
    (hR : ∀ m ≥ N, lexGo .core3 m R = some ts) :
    ∀ m ≥ N + constF32HeaderText.length,
      lexGo .core3 m (constF32HeaderText.toList ++ R) = some (constF32HeaderToks ++ ts) := by
  intro m hm
  have wh : WF constF32HeaderPieces = true := by decide
  have := lex_pieces _ wh R ts N hR m
    (by rw [← constF32HeaderText_chars, String.length_toList]; exact hm)
  rw [constF32HeaderText_chars, this, constF32Header_toks]

theorem proper_constF32TypeTree : OpTreeWaxLex.Proper constF32TypeTree := by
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

theorem proper_constF32FuncHead : ∀ x ∈ constF32FuncHead, OpTreeWaxLex.Proper x := by
  simp only [constF32FuncHead, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl | rfl)
  · exact .atom _
  · exact .atom _
  all_goals exact .list (by simp only [List.mem_cons, List.not_mem_nil, or_false]
                            rintro x (rfl | rfl) <;> exact .atom _)

theorem doc_toks (xs : List SExp) :
    constF32HeaderToks ++ (elemToks xs ++ [.rp]) =
      elemToks [constF32TypeTree, listOf (constF32FuncHead ++ xs)] := by
  simp [constF32HeaderToks, elemToks, toks_listOf, List.append_assoc]

theorem dollar_toDigits {b : Nat} (hb : 1 < b) (hb16 : b ≤ 16) (n : Nat) :
    '$' ∉ Nat.toDigits b n := by
  have hdc : ∀ d < 16, d.digitChar ≠ '$' := by decide
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Nat.toDigits_eq_ite hb]
    by_cases h : n < b
    · simp only [h, ↓reduceIte, List.mem_singleton]
      exact fun e => hdc n (by omega) e.symm
    · simp only [h, ↓reduceIte, List.mem_append, List.mem_singleton, not_or]
      exact ⟨ih _ (Nat.div_lt_self (by omega) hb),
        fun e => hdc _ (by have := Nat.mod_lt n (show 0 < b by omega); omega) e.symm⟩

theorem dollar_mag (b : BitVec 32) : '$' ∉ (floatMag 8 23 b.toNat).toList := by
  have ts : ∀ s : String, toString s = s := fun _ => rfl
  have hz : ∀ w n, '$' ∉ (Decompile.Convert.hexDigits w n).toList := by
    intro w n
    simp only [Decompile.Convert.hexDigits, String.toList_append, String.toList_ofList,
      List.mem_append, not_or]
    refine ⟨fun h => ?_, dollar_toDigits (by decide) (by decide) n⟩
    have := List.eq_of_mem_replicate h
    exact absurd this (by decide)
  have hr : ∀ k : Int, '$' ∉ k.repr.toList := by
    intro k
    rw [Int.repr_eq_ite]
    split
    · rw [Nat.toList_repr]; exact dollar_toDigits (by decide) (by decide) _
    · rw [String.toList_append, Nat.toList_repr]
      simp only [List.mem_append, not_or]
      exact ⟨by decide, dollar_toDigits (by decide) (by decide) _⟩
  simp only [floatMag, Decompile.Convert.floatMagnitude]
  split_ifs <;> (try simp only [ts, Int.toString_eq_repr, String.toList_append, List.mem_append,
    not_or, String.toList_ofList]) <;>
    first
    | decide
    | exact ⟨by decide, dollar_toDigits (by decide) (by decide) _⟩
    | exact ⟨⟨by decide, hz _ _⟩, by decide, hr _⟩

theorem head_ne_dollar (b : BitVec 32) :
    ∀ c cs, (f32Text b).toList = c :: cs → c ≠ '$' := by
  intro c cs h hc
  subst hc
  have hm : '$' ∈ (f32Text b).toList := by rw [h]; simp
  unfold f32Text signedText at hm
  split at hm
  · simp only [String.toList_append, List.mem_append] at hm
    rcases hm with hm | hm
    · exact absurd hm (by decide)
    · exact dollar_mag b hm
  · exact dollar_mag b hm

theorem classify_f32Text (b : BitVec 32) :
    classify (f32Text b).toList = .sym (f32Text b) := by
  have hne := (F32Wat.plainWord_f32Text b).1.1
  generalize hc : (f32Text b).toList = cs at hne
  have hs : f32Text b = String.ofList cs := by rw [← hc, String.ofList_toList]
  rw [hs]
  match cs, hne, hc with
  | [c], _, _ => rfl
  | c :: d :: ds, _, hc =>
    have := head_ne_dollar b c (d :: ds) hc
    simp [classify, this]

theorem flatAtoms_f32 (b : BitVec 32) :
    flatAtoms F32Wat.f32Words [(.const (.f32 (f32Text b)) : Target.TInstr)] = constF32BodyToks b := by
  have h1 : classify ['f', '3', '2', '.', 'c', 'o', 'n', 's', 't'] = .sym "f32.const" := by
    decide
  simp [flatAtoms, F32Wat.f32Words, constF32BodyToks, h1, classify_f32Text]

/-- **The production executable reader** on the module text. -/
theorem sexpWatExec_constF32WatText (b : BitVec 32) :
    sexpWatExec? .core3 (constF32WatText b) = some (constF32WaxTree b) := by
  have hf : ∀ i ∈ [(.const (.f32 (f32Text b)) : Target.TInstr)], FlatAt 1 i (F32Wat.f32Words i) := by
    intro i hi; simp only [List.mem_singleton] at hi; subst hi; exact F32Wat.flatAt_f32 b
  have hs := renderInstrs_flat 1 F32Wat.f32Words _ hf
  have hbody : String.join ([(.const (.f32 (f32Text b)) : Target.TInstr)].map fun i =>
      (⟨1, flatText (F32Wat.f32Words i)⟩ : Wat.Line).render ++ "\n") =
      (constF32BodyLine b).render ++ "\n" := by
    simp [F32Wat.f32Words, flatText, constF32BodyLine]
  rw [hbody] at hs
  unfold sexpWatExec? lexExec?
  have hb := lex_renderInstrs_flat 1 F32Wat.f32Words _ hf hs [')', '\n'] [.rp] 3
    OneFuncText.lex_close
  have hl := lex_constF32HeaderText _ _ _ hb
  have hct : (constF32WatText b).toList = constF32HeaderText.toList ++
      (((constF32BodyLine b).render ++ "\n").toList ++ [')', '\n']) := by
    simp [constF32WatText, String.toList_append, List.append_assoc]
  rw [hct, hl _ (by simp only [List.length_append, String.length_toList, List.length_cons,
      List.length_nil] at *; omega),
    doc_toks, flatAtoms_f32]
  simp only [Option.bind_some, bracketExec?, treesExec?]
  have hp : ∀ x ∈ [constF32TypeTree, listOf (constF32FuncHead ++ constF32BodyToks b)],
      OpTreeWaxLex.Proper x := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl)
    · exact proper_constF32TypeTree
    · refine .list ?_
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact proper_constF32FuncHead x hx
      · simp only [constF32BodyToks, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> exact .atom _
  have hgo : ∀ m ≥ 1, treesGo m [] = some ([], []) := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rfl
  have := brackets_elems _ (fun x hx => brackets (hp x hx)) [] [] [] 1 hgo
    ((elemToks [constF32TypeTree, listOf (constF32FuncHead ++ constF32BodyToks b)]).length + 1)
    (by omega)
  simp only [List.append_nil] at this
  rw [this]
  rfl

/-- The same, through the full production reader. -/
theorem sexpWatFullExec_constF32WatText (b : BitVec 32) :
    sexpWatFullExec? .core3 (constF32WatText b) = some (constF32WaxTree b) :=
  sexpWatFullExec?_of_bytes (sexpWatByteExec?_of_original (sexpWatExec_constF32WatText b))

/-! ## Read-back -/

theorem textCore_constF32WatText (b : BitVec 32) :
    CoreWat.textCore (constF32WatText b) = some (constF32 b) := by
  rw [CoreWat.textCore, sexpWatFullExec_constF32WatText, Option.bind_some]
  exact parseSupported_c b

theorem roundTrip_constF32 (b : BitVec 32) :
    ((Decompile.Convert.decompile (constF32 b)).toOption.bind fun a =>
      (Render.render a).toOption.bind fun s =>
        (Pipeline.compileWat {} .plain s.toUTF8).toOption.bind CoreWat.textCore) =
      some (constF32 b) := by
  obtain ⟨s, hr, hc⟩ := F32Wat.compileWat_render_constF32 b
  rw [decompile_constF32, Except.toOption, Option.bind_some, hr, Except.toOption,
    Option.bind_some, hc, Except.toOption, Option.bind_some]
  exact textCore_constF32WatText b

theorem bytes_wat_core_constF32 {b : BitVec 32} {bytes : ByteArray}
    (hd : Silmaril.Wasm.Binary.Core.Decode.decodeModule bytes = .ok (constF32 b)) :
    ∃ s, Decompile.Convert.decompileBytes bytes =
        .ok (constModuleAst .f32 (Decompile.Convert.floatLit .f32 b)) ∧
      Render.render (constModuleAst .f32 (Decompile.Convert.floatLit .f32 b)) = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 = .ok (constF32WatText b) ∧
      CoreWat.textCore (constF32WatText b) = some (constF32 b) := by
  obtain ⟨s, hr, hc⟩ := F32Wat.compileWat_render_constF32 b
  obtain ⟨_, _, _, h1, -⟩ := F32BytesSource.constF32_decoded_source_compile b hd
  exact ⟨s, h1, hr, hc, textCore_constF32WatText b⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F32WatReadback
