module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstExp.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Render.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstReloc.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Render.Defs
public import Silmaril.Wasm.Wax.Full.Parse.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstExp
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.GConstExpLex
-- Scoped to this proof module: the parser's range loops unfold only with the bodies of
-- `Init.Data.Range.Basic` visible (as in `ParamParse`).
import all Init.Data.Range.Basic

@[expose] public section

/-! # Proofs: render, parse and the located source prefix of the exported constant global

* `render_gConstExpAst`: production `Render.render (gConstExpAst b n) = .ok (gConstExpText b n)`,
  for a symbolic name: the attribute is printed as `#[export = <stringLit of n's bytes>]`;
* `parseTokens_gConstExpToks`: the production parser on the token stream, relocated to
  `Loc.dummy`, is `gConstExpAst b n`. The name is carried as the string token's bytes, which the
  parser stores without inspecting them, so this is definitional unfolding for a symbolic `n`;
* `gConstExpAstAt_of_sameUpToLoc`, `sourcePrefix_located`: every module equal to
  `gConstExpAst b n` up to locations is the located template, so the production source prefix
  of `gConstI32Exp b (some n)` is `gConstExpAstAt b n ls gl el` for some locations. The lexer
  step is `GConstExpLex`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstExpSource

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem globalName_zero : Convert.globalName 0 = "g_0" := by
  simp only [Convert.globalName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits, Nat.toDigits_zero]
  rfl

theorem run_bytes : "run".toUTF8.toList = [114, 117, 110] := by with_unfolding_all decide

/-! ## Render -/

theorem gConstExpAst_eq (b : BitVec 32) (n : String) :
    gConstExpAst b n =
      if b.toInt < 0 then gExpAstNeg n (-b.toInt).toNat else gExpAstPos n b.toInt.toNat := by
  have e : Convert.unascribe (Convert.intLit .i32 b) =
      if b.toInt < 0 then Convert.mk (.unOp (Convert.L .neg)
        (Convert.mk (.int (toString (-b.toInt).toNat))))
      else Convert.mk (.int (toString b.toInt.toNat)) := by
    have e0 : Convert.intLit .i32 b =
        if b.toInt < 0 then Convert.mk (.unOp (Convert.L .neg)
          (Convert.mk (.int (toString (-b.toInt).toNat))))
        else Convert.mk (.int (toString b.toInt.toNat)) := rfl
    rw [e0]; split <;> rfl
  unfold gConstExpAst gExpAstNeg gExpAstPos
  rw [e]
  split <;> rfl

theorem render_gExpAstPos (n : String) (k : Nat) : Render.render (gExpAstPos n k) =
    .ok ("type t_0 = fn() -> i32;\n#[export = " ++ expLit n ++ "]\nconst g_0: i32 = " ++
      toString k ++ ";\n#[export = \"run\"]\nfn f_0: t_0() -> i32 {\n    g_0;\n}\n") := by
  refine (show Render.render (gExpAstPos n k) = .ok _ from by with_unfolding_all rfl).trans ?_
  congr 1
  simp [typeName_zero, funcName_zero, globalName_zero, stringLit_run, expLit,
    Convert.stringAttr, Convert.ident, Located.noLoc, Convert.L, Convert.mk, Instr.noLoc,
    Render.indent, Render.braced, Instr.ofDesc, Render.startsWithBlock, String.append_assoc,
    toString]
  rw [← String.toList_inj]
  simp

theorem render_gExpAstNeg (n : String) (k : Nat) : Render.render (gExpAstNeg n k) =
    .ok ("type t_0 = fn() -> i32;\n#[export = " ++ expLit n ++ "]\nconst g_0: i32 = -" ++
      toString k ++ ";\n#[export = \"run\"]\nfn f_0: t_0() -> i32 {\n    g_0;\n}\n") := by
  refine (show Render.render (gExpAstNeg n k) = .ok _ from by with_unfolding_all rfl).trans ?_
  congr 1
  simp [typeName_zero, funcName_zero, globalName_zero, stringLit_run, expLit,
    Convert.stringAttr, Convert.ident, Located.noLoc, Convert.L, Convert.mk, Instr.noLoc,
    Render.indent, Render.braced, Instr.ofDesc, Render.startsWithBlock, String.append_assoc,
    toString]
  rw [← String.toList_inj]
  simp [not_prefix_toDigits (c := '-') (by decide), not_prefix_toDigits (c := '+') (by decide),
    not_prefix_toDigits (c := '!') (by decide), Render.paren, Render.unOp, Render.pUnary,
    Render.pAssign, Nat.repr_eq_ofList_toDigits]

theorem render_gConstExpAst (b : BitVec 32) (n : String) :
    Render.render (gConstExpAst b n) = .ok (gConstExpText b n) := by
  rw [gConstExpAst_eq, gConstExpText, Literal.intSpelling]
  split
  · rw [render_gExpAstNeg]
    simp only [String.append_assoc]
    rfl
  · rw [render_gExpAstPos]

/-! ## Parse -/

theorem parse_pos (n : String) (k : Nat) :
    (parseTokens (gConstExpToks n false (toString k))).map (relocModule Loc.dummy) =
      .ok (gExpAstPos n k) := by
  rw [gExpAstPos, typeName_zero, funcName_zero, globalName_zero, Decompile.Convert.stringAttr,
    Decompile.Convert.stringAttr, run_bytes]
  with_unfolding_all rfl

theorem parse_neg (n : String) (k : Nat) :
    (parseTokens (gConstExpToks n true (toString k))).map (relocModule Loc.dummy) =
      .ok (gExpAstNeg n k) := by
  rw [gExpAstNeg, typeName_zero, funcName_zero, globalName_zero, Decompile.Convert.stringAttr,
    Decompile.Convert.stringAttr, run_bytes]
  with_unfolding_all rfl

theorem parseTokens_gConstExpToks (b : BitVec 32) (n : String) :
    (parseTokens (gConstExpToks n (decide (b.toInt < 0)) (toString b.toInt.natAbs))).map
      (relocModule Loc.dummy) = .ok (gConstExpAst b n) := by
  rw [gConstExpAst_eq]
  by_cases h : b.toInt < 0
  · have e : b.toInt.natAbs = (-b.toInt).toNat := by omega
    simp only [h, ↓reduceIte, decide_true, e]
    exact parse_neg _ _
  · have e : b.toInt.natAbs = b.toInt.toNat := by omega
    simp only [h, ↓reduceIte, decide_false, e]
    exact parse_pos _ _

theorem parse_gConstExp (b : BitVec 32) (n : String) :
    ∃ p, parseTokens (gConstExpToks n (decide (b.toInt < 0)) (toString b.toInt.natAbs)) = .ok p ∧
      SameUpToLoc p (gConstExpAst b n) := by
  have h := parseTokens_gConstExpToks b n
  cases hp : parseTokens (gConstExpToks n (decide (b.toInt < 0)) (toString b.toInt.natAbs)) with
  | error e => rw [hp] at h; cases h
  | ok p =>
    rw [hp] at h
    have hr : relocModule Loc.dummy p = gConstExpAst b n := by simpa [Except.map] using h
    refine ⟨p, rfl, (sameUpToLoc_iff Loc.dummy).mpr ?_⟩
    rw [← hr, relocModule_relocModule]

theorem parseString_gConstExpText (b : BitVec 32) (n : String) :
    ∃ p, parseString (gConstExpText b n) = .ok p ∧ SameUpToLoc p (gConstExpAst b n) := by
  obtain ⟨p, hp, hs⟩ := parse_gConstExp b n
  refine ⟨p, ?_, hs⟩
  simp only [parseString, parseBytes, LexInt.GConstExpLex.lex_gConstExpText]
  exact hp

/-! ## The located template -/

theorem gConstExpAstAt_dummy (b : BitVec 32) (n : String) :
    gConstExpAstAt b n .dummy .dummy .dummy = gConstExpAst b n := by
  unfold gConstExpAstAt gConstExpAst
  simp only [Convert.L, Convert.ident, Convert.mk, Convert.stringAttr, typeName_zero,
    funcName_zero, globalName_zero]
  have e : Convert.unascribe (Convert.intLit .i32 b) =
      intLitAt b Loc.dummy Loc.dummy Loc.dummy := by
    have e0 : Convert.intLit .i32 b =
        if b.toInt < 0 then Convert.mk (.unOp (Convert.L .neg)
          (Convert.mk (.int (toString (-b.toInt).toNat))))
        else Convert.mk (.int (toString b.toInt.toNat)) := rfl
    rw [e0]
    unfold intLitAt
    split <;> rfl
  rw [e]
  rfl

theorem lit_inv (b : BitVec 32) {l : Loc} {i : Instr Loc}
    (H : relocInstr l i = intLitAt b Loc.dummy Loc.dummy Loc.dummy) :
    ∃ lo lop li, i = intLitAt b lo lop li := by
  unfold intLitAt at H ⊢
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

theorem gConstExpAstAt_of_reloc (b : BitVec 32) (n : String) {p : Module Loc}
    (H : relocModule Loc.dummy p = gConstExpAstAt b n .dummy .dummy .dummy) :
    ∃ ls gl el, p = gConstExpAstAt b n ls gl el := by
  have hi32 : (ValType.i32 : ValType) = .i32 ∨ ValType.i32 = .i64 ∨ ValType.i32 = .f32 ∨
      ValType.i32 = .f64 := Or.inl rfl
  rcases p with _ | ⟨⟨d1, l1⟩, _ | ⟨⟨d2, l2⟩, _ | ⟨⟨d3, l3⟩, _ | ⟨f4, p⟩⟩⟩⟩ <;>
    simp only [relocModule, relocLocatedFields, relocLocatedField, gConstExpAstAt, reduceCtorEq,
      List.cons.injEq, Located.mk.injEq, and_false, List.nil_eq] at H
  obtain ⟨⟨h1, -⟩, ⟨h2, -⟩, ⟨h3, -⟩, -⟩ := H
  -- the type field
  cases d1 <;> simp only [relocField, reduceCtorEq, ModuleField.type_.injEq] at h1
  simp only [relocRecType, List.map_eq_singleton_iff] at h1
  obtain ⟨⟨⟨⟨tn, tl⟩, st⟩, le⟩, rfl, he⟩ := h1
  simp only [relocIdent, Located.mk.injEq, Prod.mk.injEq] at he
  obtain ⟨⟨⟨rfl, -⟩, hst⟩, -⟩ := he
  rw [ConstReloc.subType_inv hi32 hst]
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
  rw [ConstReloc.valType_inv hi32 hgt]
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
  rw [ConstReloc.funcType_inv hi32 hs]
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
    by simp [gConstExpAstAt, exportRunAt, exportNameAt]⟩

theorem gConstExpAstAt_of_sameUpToLoc (b : BitVec 32) (n : String) {p : Module Loc}
    (h : SameUpToLoc p (gConstExpAst b n)) : ∃ ls gl el, p = gConstExpAstAt b n ls gl el := by
  apply gConstExpAstAt_of_reloc b n
  have hd : relocModule Loc.dummy (gConstExpAstAt b n .dummy .dummy .dummy) =
      gConstExpAstAt b n .dummy .dummy .dummy := by
    unfold gConstExpAstAt intLitAt
    split <;> rfl
  rw [← hd, gConstExpAstAt_dummy]
  exact (sameUpToLoc_iff Loc.dummy).mp h

theorem parse_located (b : BitVec 32) (n : String) :
    ∃ ls gl el, parseString (gConstExpText b n) = .ok (gConstExpAstAt b n ls gl el) := by
  obtain ⟨p, hp, hs⟩ := parseString_gConstExpText b n
  obtain ⟨ls, gl, el, rfl⟩ := gConstExpAstAt_of_sameUpToLoc b n hs
  exact ⟨ls, gl, el, hp⟩

theorem sourcePrefix_located (b : BitVec 32) (n : String) (hn : n ≠ "run") :
    ∃ ls gl el, RoundTrip.sourcePrefix (gConstI32Exp b (some n)) =
      .ok (gConstExpAstAt b n ls gl el) := by
  obtain ⟨ls, gl, el, hp⟩ := parse_located b n
  exact ⟨ls, gl, el, RoundTrip.sourcePrefix_of_stages _ _ _ _
    (GlobalConstExp.decompile_gConstExp b n hn) (render_gConstExpAst b n) hp⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstExpSource
