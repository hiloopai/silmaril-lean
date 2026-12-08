module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstI64Exp.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Render.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstReloc.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Render.Defs
public import Silmaril.Wasm.Wax.Full.Parse.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstI64Exp
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.GConstI64ExpLex
-- Scoped to this proof module: the parser's range loops unfold only with the bodies of
-- `Init.Data.Range.Basic` visible (as in `ParamParse`).
import all Init.Data.Range.Basic

@[expose] public section

/-! # Proofs: render, parse and the located source prefix of the exported `i64` constant global

* `render_gConstI64ExpAst`: production `Render.render (gConstI64ExpAst b n) = .ok (gConstI64ExpText b n)`,
  for a symbolic name: the attribute is printed as `#[export = <stringLit of n's bytes>]`;
* `parseTokens_gConstI64ExpToks`: the production parser on the token stream, relocated to
  `Loc.dummy`, is `gConstI64ExpAst b n`. The name is carried as the string token's bytes, which the
  parser stores without inspecting them, so this is definitional unfolding for a symbolic `n`;
* `gConstI64ExpAstAt_of_sameUpToLoc`, `sourcePrefix_located`: every module equal to
  `gConstI64ExpAst b n` up to locations is the located template, so the production source prefix
  of `gConstI64Exp b (some n)` is `gConstI64ExpAstAt b n ls gl el` for some locations. The lexer
  step is `GConstI64ExpLex`.

The `i64` port of `ParamGlobalConstExpSource` (#9889); the literal's sign split is that of
`ParamGlobalConstI64Source` (#9825). -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64ExpSource

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem globalName_zero : Convert.globalName 0 = "g_0" := by
  simp only [Convert.globalName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits, Nat.toDigits_zero]
  rfl

theorem run_bytes : "run".toUTF8.toList = [114, 117, 110] := by with_unfolding_all decide

/-! ## Render -/

theorem gConstI64ExpAst_eq (b : BitVec 64) (n : String) :
    gConstI64ExpAst b n =
      if b.toInt < 0 then gI64ExpAstNeg n (-b.toInt).toNat else gI64ExpAstPos n b.toInt.toNat := by
  have e : Convert.unascribe (Convert.intLit .i64 b) =
      if b.toInt < 0 then Convert.mk (.unOp (Convert.L .neg)
        (Convert.mk (.int (toString (-b.toInt).toNat))))
      else Convert.mk (.int (toString b.toInt.toNat)) := by
    have e0 : Convert.unascribe (Convert.intLit .i64 b) =
        if b.toInt < 0 then Convert.mk (.unOp (Convert.L .neg)
          (Convert.mk (.int (toString (-b.toInt).toNat))))
        else Convert.mk (.int (toString b.toInt.toNat)) := rfl
    rw [e0]
  unfold gConstI64ExpAst gI64ExpAstNeg gI64ExpAstPos
  rw [e]
  split <;> rfl

theorem render_gI64ExpAstPos (n : String) (k : Nat) : Render.render (gI64ExpAstPos n k) =
    .ok ("type t_0 = fn() -> i64;\n#[export = " ++ expLit n ++ "]\nconst g_0: i64 = " ++
      toString k ++ ";\n#[export = \"run\"]\nfn f_0: t_0() -> i64 {\n    g_0;\n}\n") := by
  refine (show Render.render (gI64ExpAstPos n k) = .ok _ from by with_unfolding_all rfl).trans ?_
  congr 1
  simp [typeName_zero, funcName_zero, globalName_zero, stringLit_run, expLit,
    Convert.stringAttr, Convert.ident, Located.noLoc, Convert.L, Convert.mk, Instr.noLoc,
    Render.indent, Render.braced, Instr.ofDesc, Render.startsWithBlock, String.append_assoc,
    toString]
  rw [← String.toList_inj]
  simp

theorem render_gI64ExpAstNeg (n : String) (k : Nat) : Render.render (gI64ExpAstNeg n k) =
    .ok ("type t_0 = fn() -> i64;\n#[export = " ++ expLit n ++ "]\nconst g_0: i64 = -" ++
      toString k ++ ";\n#[export = \"run\"]\nfn f_0: t_0() -> i64 {\n    g_0;\n}\n") := by
  refine (show Render.render (gI64ExpAstNeg n k) = .ok _ from by with_unfolding_all rfl).trans ?_
  congr 1
  simp [typeName_zero, funcName_zero, globalName_zero, stringLit_run, expLit,
    Convert.stringAttr, Convert.ident, Located.noLoc, Convert.L, Convert.mk, Instr.noLoc,
    Render.indent, Render.braced, Instr.ofDesc, Render.startsWithBlock, String.append_assoc,
    toString]
  rw [← String.toList_inj]
  simp [not_prefix_toDigits (c := '-') (by decide), not_prefix_toDigits (c := '+') (by decide),
    not_prefix_toDigits (c := '!') (by decide), Render.paren, Render.unOp, Render.pUnary,
    Render.pAssign, Nat.repr_eq_ofList_toDigits]

theorem render_gConstI64ExpAst (b : BitVec 64) (n : String) :
    Render.render (gConstI64ExpAst b n) = .ok (gConstI64ExpText b n) := by
  rw [gConstI64ExpAst_eq, gConstI64ExpText, Literal.intSpelling]
  split
  · rw [render_gI64ExpAstNeg]
    simp only [String.append_assoc]
    rfl
  · rw [render_gI64ExpAstPos]

/-! ## Parse -/

theorem parse_pos (n : String) (k : Nat) :
    (parseTokens (gConstI64ExpToks n false (toString k))).map (relocModule Loc.dummy) =
      .ok (gI64ExpAstPos n k) := by
  rw [gI64ExpAstPos, typeName_zero, funcName_zero, globalName_zero, Decompile.Convert.stringAttr,
    Decompile.Convert.stringAttr, run_bytes]
  with_unfolding_all rfl

theorem parse_neg (n : String) (k : Nat) :
    (parseTokens (gConstI64ExpToks n true (toString k))).map (relocModule Loc.dummy) =
      .ok (gI64ExpAstNeg n k) := by
  rw [gI64ExpAstNeg, typeName_zero, funcName_zero, globalName_zero, Decompile.Convert.stringAttr,
    Decompile.Convert.stringAttr, run_bytes]
  with_unfolding_all rfl

theorem parseTokens_gConstI64ExpToks (b : BitVec 64) (n : String) :
    (parseTokens (gConstI64ExpToks n (decide (b.toInt < 0)) (toString b.toInt.natAbs))).map
      (relocModule Loc.dummy) = .ok (gConstI64ExpAst b n) := by
  rw [gConstI64ExpAst_eq]
  by_cases h : b.toInt < 0
  · have e : b.toInt.natAbs = (-b.toInt).toNat := by omega
    simp only [h, ↓reduceIte, decide_true, e]
    exact parse_neg _ _
  · have e : b.toInt.natAbs = b.toInt.toNat := by omega
    simp only [h, ↓reduceIte, decide_false, e]
    exact parse_pos _ _

theorem parse_gConstI64Exp (b : BitVec 64) (n : String) :
    ∃ p, parseTokens (gConstI64ExpToks n (decide (b.toInt < 0)) (toString b.toInt.natAbs)) = .ok p ∧
      SameUpToLoc p (gConstI64ExpAst b n) := by
  have h := parseTokens_gConstI64ExpToks b n
  cases hp : parseTokens (gConstI64ExpToks n (decide (b.toInt < 0)) (toString b.toInt.natAbs)) with
  | error e => rw [hp] at h; cases h
  | ok p =>
    rw [hp] at h
    have hr : relocModule Loc.dummy p = gConstI64ExpAst b n := by simpa [Except.map] using h
    refine ⟨p, rfl, (sameUpToLoc_iff Loc.dummy).mpr ?_⟩
    rw [← hr, relocModule_relocModule]

theorem parseString_gConstI64ExpText (b : BitVec 64) (n : String) :
    ∃ p, parseString (gConstI64ExpText b n) = .ok p ∧ SameUpToLoc p (gConstI64ExpAst b n) := by
  obtain ⟨p, hp, hs⟩ := parse_gConstI64Exp b n
  refine ⟨p, ?_, hs⟩
  simp only [parseString, parseBytes, LexInt.GConstI64ExpLex.lex_gConstI64ExpText]
  exact hp

/-! ## The located template -/

theorem gConstI64ExpAstAt_dummy (b : BitVec 64) (n : String) :
    gConstI64ExpAstAt b n .dummy .dummy .dummy = gConstI64ExpAst b n := by
  unfold gConstI64ExpAstAt gConstI64ExpAst
  simp only [Convert.L, Convert.ident, Convert.mk, Convert.stringAttr, typeName_zero,
    funcName_zero, globalName_zero]
  have e : Convert.unascribe (Convert.intLit .i64 b) =
      intLitAt64 b Loc.dummy Loc.dummy Loc.dummy := by
    have e0 : Convert.unascribe (Convert.intLit .i64 b) =
        if b.toInt < 0 then Convert.mk (.unOp (Convert.L .neg)
          (Convert.mk (.int (toString (-b.toInt).toNat))))
        else Convert.mk (.int (toString b.toInt.toNat)) := rfl
    rw [e0]
    unfold intLitAt64
    split <;> rfl
  rw [e]
  rfl

theorem lit_inv (b : BitVec 64) {l : Loc} {i : Instr Loc}
    (H : relocInstr l i = intLitAt64 b Loc.dummy Loc.dummy Loc.dummy) :
    ∃ lo lop li, i = intLitAt64 b lo lop li := by
  unfold intLitAt64 at H ⊢
  split at H
  · rename_i hneg
    obtain ⟨lo, lop, li, rfl⟩ := ConstReloc.neg_inv H
    exact ⟨lo, lop, li, by simp [hneg]⟩
  · rename_i hneg
    obtain ⟨lo, rfl⟩ := ConstReloc.int_inv H
    exact ⟨lo, lo, lo, by simp [hneg]⟩

theorem get_inv {l l' l'' : Loc} {i : Instr Loc} {x : String}
    (H : relocInstr l i = .mk (.get ⟨x, l'⟩) l'' {}) :
    ∃ le li, i = .mk (.get ⟨x, li⟩) le {} := by
  obtain ⟨d, le, h⟩ := i
  simp only [relocInstr, Instr.mk.injEq] at H
  obtain ⟨hd, -, hh⟩ := H
  cases d <;> simp only [relocDesc, reduceCtorEq, InstrDesc.get.injEq] at hd
  rename_i y
  obtain ⟨yn, yl⟩ := y
  simp only [relocIdent, Located.mk.injEq] at hd
  obtain ⟨rfl, -⟩ := hd
  exact ⟨le, yl, by rw [ConstReloc.hints_inv hh]⟩

theorem gConstI64ExpAstAt_of_reloc (b : BitVec 64) (n : String) {p : Module Loc}
    (H : relocModule Loc.dummy p = gConstI64ExpAstAt b n .dummy .dummy .dummy) :
    ∃ ls gl el, p = gConstI64ExpAstAt b n ls gl el := by
  have hi64 : (ValType.i64 : ValType) = .i32 ∨ ValType.i64 = .i64 ∨ ValType.i64 = .f32 ∨
      ValType.i64 = .f64 := Or.inr (Or.inl rfl)
  rcases p with _ | ⟨⟨d1, l1⟩, _ | ⟨⟨d2, l2⟩, _ | ⟨⟨d3, l3⟩, _ | ⟨f4, p⟩⟩⟩⟩ <;>
    simp only [relocModule, relocLocatedFields, relocLocatedField, gConstI64ExpAstAt, reduceCtorEq,
      List.cons.injEq, Located.mk.injEq, and_false, List.nil_eq] at H
  obtain ⟨⟨h1, -⟩, ⟨h2, -⟩, ⟨h3, -⟩, -⟩ := H
  -- the type field
  cases d1 <;> simp only [relocField, reduceCtorEq, ModuleField.type_.injEq] at h1
  simp only [relocRecType, List.map_eq_singleton_iff] at h1
  obtain ⟨⟨⟨⟨tn, tl⟩, st⟩, le⟩, rfl, he⟩ := h1
  simp only [relocIdent, Located.mk.injEq, Prod.mk.injEq] at he
  obtain ⟨⟨⟨rfl, -⟩, hst⟩, -⟩ := he
  rw [ConstReloc.subType_inv hi64 hst]
  -- the global field
  cases d2 <;> simp only [relocField, reduceCtorEq, ModuleField.global.injEq] at h2
  rename_i gx gm gt ginit gas
  obtain ⟨hgx, rfl, hgt, hginit, hgas⟩ := h2
  obtain ⟨gxn, gxl⟩ := gx
  simp only [relocIdent, Located.mk.injEq] at hgx
  obtain ⟨rfl, -⟩ := hgx
  cases gt with
  | none => simp at hgt
  | some gt =>
  simp only [Option.map_some, Option.some.injEq] at hgt
  rw [ConstReloc.valType_inv hi64 hgt]
  obtain ⟨lo, lop, li, rfl⟩ := lit_inv b hginit
  simp only [List.map_eq_singleton_iff] at hgas
  obtain ⟨⟨gan, gav, gag, gasp⟩, rfl, hga⟩ := hgas
  simp only [exportNameAt, relocAttribute, Attribute.mk.injEq, Option.map_eq_none_iff] at hga
  obtain ⟨rfl, hgv, rfl, -⟩ := hga
  cases gav with
  | none => simp [relocOptInstr] at hgv
  | some gv =>
  simp only [relocOptInstr, Option.some.injEq] at hgv
  obtain ⟨glv, rfl⟩ := ConstReloc.string_inv hgv
  -- the function field
  cases d3 <;> simp only [relocField, reduceCtorEq] at h3
  rename_i x t sg bd as
  obtain ⟨lb, body⟩ := bd
  simp only [ModuleField.func.injEq, Prod.mk.injEq] at h3
  obtain ⟨hx, ht, hs, ⟨hlb, hbody⟩, has⟩ := h3
  obtain ⟨xn, xl⟩ := x
  simp only [relocIdent, Located.mk.injEq] at hx
  obtain ⟨rfl, -⟩ := hx
  cases t with
  | none => simp at ht
  | some t =>
  obtain ⟨tn', tl'⟩ := t
  simp only [Option.map_some, Option.some.injEq, relocIdent, Located.mk.injEq] at ht
  obtain ⟨rfl, -⟩ := ht
  cases sg with
  | none => simp at hs
  | some sg =>
  simp only [Option.map_some, Option.some.injEq] at hs
  rw [ConstReloc.funcType_inv hi64 hs]
  cases lb with
  | some _ => simp at hlb
  | none =>
  simp only [List.map_eq_singleton_iff] at has
  obtain ⟨⟨an, av, ag, asp⟩, rfl, ha⟩ := has
  simp only [exportRunAt, relocAttribute, Attribute.mk.injEq, Option.map_eq_none_iff] at ha
  obtain ⟨rfl, hv, rfl, -⟩ := ha
  cases av with
  | none => simp [relocOptInstr] at hv
  | some v =>
  simp only [relocOptInstr, Option.some.injEq] at hv
  obtain ⟨lv, rfl⟩ := ConstReloc.string_inv hv
  rcases body with _ | ⟨i, _ | ⟨_, _⟩⟩ <;> simp [relocInstrs] at hbody
  obtain ⟨ge, gi, rfl⟩ := get_inv hbody
  exact ⟨⟨l1, le, tl, l3, xl, tl', lv, asp, lo, lop, li⟩, ⟨l2, gxl, ge, gi⟩, ⟨glv, gasp⟩,
    by simp [gConstI64ExpAstAt, exportRunAt, exportNameAt]⟩

theorem gConstI64ExpAstAt_of_sameUpToLoc (b : BitVec 64) (n : String) {p : Module Loc}
    (h : SameUpToLoc p (gConstI64ExpAst b n)) : ∃ ls gl el, p = gConstI64ExpAstAt b n ls gl el := by
  apply gConstI64ExpAstAt_of_reloc b n
  have hd : relocModule Loc.dummy (gConstI64ExpAstAt b n .dummy .dummy .dummy) =
      gConstI64ExpAstAt b n .dummy .dummy .dummy := by
    unfold gConstI64ExpAstAt intLitAt64
    split <;> rfl
  rw [← hd, gConstI64ExpAstAt_dummy]
  exact (sameUpToLoc_iff Loc.dummy).mp h

theorem parse_located (b : BitVec 64) (n : String) :
    ∃ ls gl el, parseString (gConstI64ExpText b n) = .ok (gConstI64ExpAstAt b n ls gl el) := by
  obtain ⟨p, hp, hs⟩ := parseString_gConstI64ExpText b n
  obtain ⟨ls, gl, el, rfl⟩ := gConstI64ExpAstAt_of_sameUpToLoc b n hs
  exact ⟨ls, gl, el, hp⟩

theorem sourcePrefix_located (b : BitVec 64) (n : String) (hn : n ≠ "run") :
    ∃ ls gl el, RoundTrip.sourcePrefix (gConstI64Exp b (some n)) =
      .ok (gConstI64ExpAstAt b n ls gl el) := by
  obtain ⟨ls, gl, el, hp⟩ := parse_located b n
  exact ⟨ls, gl, el, RoundTrip.sourcePrefix_of_stages _ _ _ _
    (GlobalConstI64Exp.decompile_gConstI64Exp b n hn) (render_gConstI64ExpAst b n) hp⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64ExpSource
