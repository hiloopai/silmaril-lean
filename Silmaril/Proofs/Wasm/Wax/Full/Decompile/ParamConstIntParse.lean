module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstIntReadback.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeSourceParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxContext.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxFunc
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxContext
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxModule
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeSourceParse
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeSourceParse
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeWaxField
import all Init.Data.String.Defs

@[expose] public section

/-! # Proofs: `parseSupported?` reads the zero-parameter constant tree as the module

This is the zero-parameter analogue of `CTreeWaxField`'s generic part (#8806, #8828). Only the
header- and context-specific steps are new:
* `constFuncHeader`, `header_c`, `typeUse_c` (no parameters), `func_c`, `field_c`, `hint_c`;
* `constTypeCtx` and `constPassCtx`, with their `Ok` checks.

The generic steps are reused read-only:
* `exports_lit`, `index_t0`, `pgroup_step` (`OpTreeWaxFunc`);
* `hints_quiet`, `mapCertified_pair`, `implicitTypes_nil` (`OpTreeWaxContext`);
* `bind_of_val` (`OpTreeWaxModule`);
* `plain_const` and `constKw_ne` (`CTreeSourceParse`);
* `spelling_quiet` (`CTreeWaxField`).

`lit_expr` reads the literal's tokens in any context, since a constant needs no locals.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstIntParse

open Silmaril Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Formats.SExpEncoding Silmaril.Wasm.Text.Core
open OpTreeWaxFunc OpTreeWaxContext OpTreeWaxModule

/-! ## The literal body, in any context -/

theorem lit_expr (I : IdCtx) (t : IntType) (b : BitVec t.width) :
    (Source.expr? I (CTree.lit b).srcToks).map Subtype.val = some [.intConst t b] := by
  unfold Source.expr?
  have hF := OpTreeSourceParse.foldl_ge (CTree.lit b).srcToks 1
  have hl : (CTree.lit b).srcToks.length = 2 := rfl
  obtain ⟨f', hf'⟩ : ∃ f', (CTree.lit b).srcToks.foldl (fun n x => n + syntaxNodes x + 1) 1 =
      f' + 2 := ⟨(CTree.lit b).srcToks.foldl (fun n x => n + syntaxNodes x + 1) 1 - 2, by omega⟩
  rw [hf', show (CTree.lit (t := t) b).srcToks = .atom (.sym (constKw t)) ::
      ([.atom (.sym (Decompile.Literal.intSpelling b))] ++ []) from rfl,
    pgroup_step (f' + 1) I (constKw t) _ [] _ (CTreeSourceParse.constKw_ne t)
      (by have := CTreeSourceParse.plain_const I t b []; simpa [CTree.srcToks] using this)]
  simp [Source.exprFuel?]

/-! ## The zero-parameter function field -/

/-- The function type `[] → [T]`. -/
def constFT (t : IntType) : Silmaril.Wasm.FuncType := ⟨[], [.num (.int t)]⟩

/-- The header of the function field. -/
def constFuncHeader (t : IntType) (body : List SExp) : Source.Header :=
  ⟨some "f_0", [listOf [.atom (.sym "export"), .atom (.str [114, 117, 110])]],
    some (listOf [.atom (.sym "type"), .atom (.id "t_0")]), [],
    [listOf [.atom (.sym "result"), .atom (.sym (typeWord t))]], [], body⟩

theorem header_c (t : IntType) (b : BitVec t.width) :
    Source.header? "func" (listOf (constFuncHead t ++ (CTree.lit b).srcToks)) =
      some (constFuncHeader t (CTree.lit b).srcToks) := by
  rw [Source.header?, toList?_listOf]
  cases t <;> rfl

theorem results_c (I : IdCtx) (t : IntType) (body : List SExp) :
    (Source.concat? (Source.result? I) (constFuncHeader t body).results).map Subtype.val =
      some [.num (.int t)] := by
  cases t <;> rfl

theorem typeUse_c (I : IdCtx) (ts : List (Option String)) (t : IntType) (body : List SExp)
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

theorem exports_c (t : IntType) (body : List SExp) :
    (Source.exports? (constFuncHeader t body).exports).map Subtype.val = some ["run"] :=
  exports_lit

theorem func_c (I : IdCtx) (ts : List (Option String)) (t : IntType) (b : BitVec t.width)
    (hT : I.types = some "t_0" :: ts) (hF : functionType? I ⟨0⟩ = some (constFT t))
    (hOk : (I ++ { locals := [] }).Ok) :
    (Source.func? I (listOf (constFuncHead t ++ (CTree.lit b).srcToks))).map Subtype.val =
      some (.func ⟨⟨0⟩, [], [.intConst t b]⟩ :: selfExports ["run"],
        { funcs := [some "f_0"] }, []) := by
  have hhd := header_c t b
  set xs := (CTree.lit b).srcToks with hxs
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
  change v = [.intConst t b] at hv
  subst v
  have hd' : Source.expr?
      (I ++ { locals := [] ++ List.map Prod.snd ([] : List (Wasm.ValType × Option String)) })
      (constFuncHeader t xs).body = some ⟨[.intConst t b], pd⟩ := hd
  simp only [Source.func?, hhd, Option.bind_eq_bind, Option.bind_some, hn, htu,
    hls, List.map_nil, List.append_nil, hOk, dite_true]
  have hx' : listOf (constFuncHead t ++ xs) = Wasm.Text.L (.atom (.sym "func") ::
      (Source.idSyntax (constFuncHeader t xs).name ++ (constFuncHeader t xs).exports ++
        (constFuncHeader t xs).typeSyntax ++ (constFuncHeader t xs).locals ++
        (constFuncHeader t xs).body)) := rfl
  simp only [hd', hx', dite_true, Option.bind, Option.map]
  rfl

theorem inlineImport_c (I : IdCtx) (t : IntType) (b : BitVec t.width) :
    Source.inlineImportField? I (listOf (constFuncHead t ++ (CTree.lit b).srcToks)) = none := by
  have hh' := header_c t b
  simp only [constFuncHead, List.cons_append] at hh' ⊢
  simp only [Source.inlineImportField?, toList?_listOf, hh', Option.bind_eq_bind,
    Option.bind_some, constFuncHeader]
  rfl

theorem field_c (I : IdCtx) (ts : List (Option String)) (t : IntType) (b : BitVec t.width)
    (hT : I.types = some "t_0" :: ts) (hF : functionType? I ⟨0⟩ = some (constFT t))
    (hOk : (I ++ { locals := [] }).Ok) :
    (Source.field? I (listOf (constFuncHead t ++ (CTree.lit b).srcToks))).map Subtype.val =
      some (.func ⟨⟨0⟩, [], [.intConst t b]⟩ :: selfExports ["run"],
        { funcs := [some "f_0"] }, []) := by
  obtain ⟨p, hp, hpv⟩ := Option.map_eq_some_iff.mp (func_c I ts t b hT hF hOk)
  rw [Source.field?, inlineImport_c I t b, Option.orElse_none, toList?_listOf]
  rw [show constFuncHead t ++ (CTree.lit b).srcToks =
    .atom (.sym "func") :: ((constFuncHead t).tail ++ (CTree.lit b).srcToks) from rfl]
  simp only []
  rw [show (List.cons (.atom (.sym "func")) ((constFuncHead t).tail ++ (CTree.lit b).srcToks)) =
    constFuncHead t ++ (CTree.lit b).srcToks from rfl, hp]
  simpa using hpv

theorem lit_quiet (t : IntType) (b : BitVec t.width) : ∀ x ∈ (CTree.lit b).srcToks, Quiet x := by
  intro x hx
  simp only [CTree.srcToks, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact .inl ⟨_, rfl, by cases t <;> decide⟩
  · exact CTreeWaxField.spelling_quiet b

theorem header_c_gen (t : IntType) (xs : List SExp) (hh : ∃ a r, xs = .atom a :: r) :
    Source.header? "func" (listOf (constFuncHead t ++ xs)) = some (constFuncHeader t xs) := by
  obtain ⟨a, r, rfl⟩ := hh
  rw [Source.header?, toList?_listOf]
  cases t <;> rfl

theorem hint_c_gen (R : IdCtx) (t : IntType) (xs : List SExp) (hh : ∃ a r, xs = .atom a :: r)
    (hq : ∀ x ∈ xs, Quiet x) :
    Source.fieldHintAt R (listOf (constFuncHead t ++ xs)) = ({ funcs := [some "f_0"] }, []) := by
  have hh' := header_c_gen t xs hh
  have hq' := hints_quiet R (xs.foldl (fun n x => n + syntaxNodes x + 1) 1) xs hq
  obtain ⟨a, r, rfl⟩ := hh
  simp only [constFuncHead, List.cons_append] at hh' ⊢
  simp only [Source.fieldHintAt, toList?_listOf, hh']
  have hi : Source.headed "import" (.atom a) = false := rfl
  simp only [Source.signatureHeader, constFuncHeader, Source.syntaxTypeHints, hi, hq',
    Bool.false_eq_true, ite_false, Option.isNone_some, List.nil_append]

theorem hint_c (R : IdCtx) (t : IntType) (b : BitVec t.width) :
    Source.fieldHintAt R (listOf (constFuncHead t ++ (CTree.lit b).srcToks)) =
      ({ funcs := [some "f_0"] }, []) :=
  hint_c_gen R t _ ⟨_, _, rfl⟩ (lit_quiet t b)

/-! ## The module -/

/-- The context the type field contributes. -/
def constTypeCtx (t : IntType) : IdCtx :=
  { types := [some "t_0"], fields := [[]], typedefs := [some (funcRec (constFT t), 0)] }

/-- The context both `field?` passes of `module?` use. -/
def constPassCtx (t : IntType) : IdCtx :=
  IdCtx.concat [constTypeCtx t, { funcs := [some "f_0"] }] ++ implicitCtx []

/-- The two fields. -/
def constFields (t : IntType) (b : BitVec t.width) : List SExp :=
  [constTypeTree t, listOf (constFuncHead t ++ (CTree.lit b).srcToks)]

/-- The declarations of the function field. -/
def constFuncDecls (t : IntType) (b : BitVec t.width) : List Decl :=
  .func ⟨⟨0⟩, [], [.intConst t b]⟩ :: selfExports ["run"]

/-- The outputs of `field?` on the two fields. -/
def constPassOuts (t : IntType) (b : BitVec t.width) : List FieldOut :=
  [([.type (funcRec (constFT t))], constTypeCtx t, []),
    (constFuncDecls t b, { funcs := [some "f_0"] }, [])]

theorem field_type_c (I : IdCtx) (t : IntType) :
    (Source.field? I (constTypeTree t)).map Subtype.val =
      some ([.type (funcRec (constFT t))], constTypeCtx t, []) := by
  cases t <;> rfl

theorem hint_type_c (R : IdCtx) (t : IntType) :
    Source.fieldHintAt R (constTypeTree t) = (constTypeCtx t, []) := by
  cases t <;> rfl

theorem constPassCtx_ok (t : IntType) : (constPassCtx t).Ok := by
  cases t <;> decide

theorem constPassCtx_locals_ok (t : IntType) : (constPassCtx t ++ { locals := [] }).Ok := by
  cases t <;> decide

theorem fields_val_c (I : IdCtx) (t : IntType) (b : BitVec t.width) (fs : List SExp)
    (hI : I = constPassCtx t) (hfs : fs = constFields t b) :
    (Source.mapCertified (Source.field? I) fs).map Subtype.val = some (constPassOuts t b) := by
  subst hI hfs
  exact mapCertified_pair _ _ _ _ _ (field_type_c _ t)
    (field_c (constPassCtx t) [] t b rfl (by cases t <;> rfl) (constPassCtx_locals_ok t))

theorem moduleFields_c (t : IntType) (b : BitVec t.width) :
    (Source.moduleFields? (constWaxTree t b)).map Subtype.val = some (constFields t b) := by
  simp only [Source.moduleFields?, constWaxTree, constFields, toList?_listOf,
    Option.bind_eq_bind, Option.bind_some]
  simp

theorem provisional_c (t : IntType) (b : BitVec t.width) :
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

theorem refined_c (t : IntType) (b : BitVec t.width) :
    IdCtx.concat ((constPassOuts t b).map (·.2.1)) ++
      implicitCtx (implicitTypes (IdCtx.concat ((constPassOuts t b).map (·.2.1))).typedefs
        ((constPassOuts t b).flatMap (·.2.2))) = constPassCtx t := rfl

theorem ordered_c (t : IntType) (b : BitVec t.width) :
    Source.orderedAfter false ((constPassOuts t b).flatMap (·.1)) = true := rfl

theorem startCount_c (t : IntType) (b : BitVec t.width) :
    startCount ((constPassOuts t b).flatMap (·.1)) ≤ 1 :=
  Nat.le_of_ble_eq_true rfl

theorem module_c (t : IntType) (b : BitVec t.width) :
    (Source.module? (constWaxTree t b)).map Subtype.val =
      some (constModule (.num (.int t)) (.intConst t b)) := by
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

theorem parseCanonical_c (p : CanonicalPolicy) (t : IntType) (b : BitVec t.width) :
    parseCanonicalWith? p (constWaxTree t b) = none := by
  unfold parseCanonicalWith? parseModule?
  rw [constWaxTree, toList?_listOf]
  rfl

theorem parseSupported_c (t : IntType) (b : BitVec t.width) :
    parseSupported? (constWaxTree t b) = some (constModule (.num (.int t)) (.intConst t b)) := by
  unfold parseSupported?
  rw [parseCanonical_c]
  exact module_c t b

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstIntParse
