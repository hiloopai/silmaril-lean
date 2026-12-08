module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstI64.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Render.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstReloc.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Render.Defs
public import Silmaril.Wasm.Wax.Full.Parse.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstI64
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.GConstI64Lex
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamRender
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstSource
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstLocated
-- Scoped to this proof module: the parser's range loops unfold only with the bodies of
-- `Init.Data.Range.Basic` visible (as in `ParamParse`).
import all Init.Data.Range.Basic

@[expose] public section

/-! # Proofs: render, lex, parse and the located source prefix of the `i64` constant global

The `i64` port of `ParamGlobalConst{Source, Parse, Located}` and `LexInt.GConst`:
* `render_gConstI64Ast`: production `Render.render (gConstI64Ast b) = .ok (gConstI64Text b)`;
* `parseTokens_gConstI64Toks`: the production parser on the token stream, relocated to
  `Loc.dummy`, is `gConstI64Ast b`;
* `sourcePrefix_located`: the production source prefix of `gConstI64 b` is
  `gConstI64AstAt b ls gl` for some locations. The lexer step is `GConstI64Lex`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64Source

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

/-! ## Render -/

theorem gConstI64Ast_eq (b : BitVec 64) :
    gConstI64Ast b =
      if b.toInt < 0 then gI64AstNeg (-b.toInt).toNat else gI64AstPos b.toInt.toNat := by
  have e : Convert.unascribe (Convert.intLit .i64 b) =
      if b.toInt < 0 then Convert.mk (.unOp (Convert.L .neg)
        (Convert.mk (.int (toString (-b.toInt).toNat))))
      else Convert.mk (.int (toString b.toInt.toNat)) := by
    have e0 : Convert.unascribe (Convert.intLit .i64 b) =
        if b.toInt < 0 then Convert.mk (.unOp (Convert.L .neg)
          (Convert.mk (.int (toString (-b.toInt).toNat))))
        else Convert.mk (.int (toString b.toInt.toNat)) := rfl
    rw [e0]
  unfold gConstI64Ast gI64AstNeg gI64AstPos
  rw [e]
  split <;> rfl

theorem render_gI64AstPos (n : Nat) : Render.render (gI64AstPos n) =
    .ok ("type t_0 = fn() -> i64;\nconst g_0: i64 = " ++ toString n ++
      ";\n#[export = \"run\"]\nfn f_0: t_0() -> i64 {\n    g_0;\n}\n") := by
  refine (show Render.render (gI64AstPos n) = .ok _ from by with_unfolding_all rfl).trans ?_
  congr 1
  simp [typeName_zero, funcName_zero, GlobalConstSource.globalName_zero, stringLit_run,
    Convert.stringAttr, Convert.ident, Located.noLoc, Convert.L, Convert.mk, Instr.noLoc,
    Render.indent, Render.braced, Instr.ofDesc, Render.startsWithBlock, String.append_assoc,
    toString]
  rw [← String.toList_inj]
  simp

theorem render_gI64AstNeg (n : Nat) : Render.render (gI64AstNeg n) =
    .ok ("type t_0 = fn() -> i64;\nconst g_0: i64 = -" ++ toString n ++
      ";\n#[export = \"run\"]\nfn f_0: t_0() -> i64 {\n    g_0;\n}\n") := by
  refine (show Render.render (gI64AstNeg n) = .ok _ from by with_unfolding_all rfl).trans ?_
  congr 1
  simp [typeName_zero, funcName_zero, GlobalConstSource.globalName_zero, stringLit_run,
    Convert.stringAttr, Convert.ident, Located.noLoc, Convert.L, Convert.mk, Instr.noLoc,
    Render.indent, Render.braced, Instr.ofDesc, Render.startsWithBlock, String.append_assoc,
    toString]
  rw [← String.toList_inj]
  simp [not_prefix_toDigits (c := '-') (by decide), not_prefix_toDigits (c := '+') (by decide),
    not_prefix_toDigits (c := '!') (by decide), Render.paren, Render.unOp, Render.pUnary,
    Render.pAssign, Nat.repr_eq_ofList_toDigits]

theorem render_gConstI64Ast (b : BitVec 64) :
    Render.render (gConstI64Ast b) = .ok (gConstI64Text b) := by
  rw [gConstI64Ast_eq, gConstI64Text, Literal.intSpelling]
  split
  · rw [render_gI64AstNeg, String.append_assoc]
    rfl
  · exact render_gI64AstPos _

/-! ## Parse -/

theorem parse_pos (n : Nat) :
    (parseTokens (gConstI64Toks false (toString n))).map (relocModule Loc.dummy) =
      .ok (gI64AstPos n) := by
  have hr : "run".toUTF8.toList = [114, 117, 110] := run_bytes
  rw [gI64AstPos, typeName_zero, funcName_zero, GlobalConstSource.globalName_zero,
    Decompile.Convert.stringAttr, hr]
  with_unfolding_all rfl

theorem parse_neg (n : Nat) :
    (parseTokens (gConstI64Toks true (toString n))).map (relocModule Loc.dummy) =
      .ok (gI64AstNeg n) := by
  have hr : "run".toUTF8.toList = [114, 117, 110] := run_bytes
  rw [gI64AstNeg, typeName_zero, funcName_zero, GlobalConstSource.globalName_zero,
    Decompile.Convert.stringAttr, hr]
  with_unfolding_all rfl

theorem parseTokens_gConstI64Toks (b : BitVec 64) :
    (parseTokens (gConstI64Toks (decide (b.toInt < 0)) (toString b.toInt.natAbs))).map
      (relocModule Loc.dummy) = .ok (gConstI64Ast b) := by
  rw [gConstI64Ast_eq]
  by_cases h : b.toInt < 0
  · have e : b.toInt.natAbs = (-b.toInt).toNat := by omega
    simp only [h, ↓reduceIte, decide_true, e]
    exact parse_neg _
  · have e : b.toInt.natAbs = b.toInt.toNat := by omega
    simp only [h, ↓reduceIte, decide_false, e]
    exact parse_pos _

theorem parse_gConstI64 (b : BitVec 64) :
    ∃ p, parseTokens (gConstI64Toks (decide (b.toInt < 0)) (toString b.toInt.natAbs)) = .ok p ∧
      SameUpToLoc p (gConstI64Ast b) := by
  have h := parseTokens_gConstI64Toks b
  cases hp : parseTokens (gConstI64Toks (decide (b.toInt < 0)) (toString b.toInt.natAbs)) with
  | error e => rw [hp] at h; cases h
  | ok p =>
    rw [hp] at h
    have hr : relocModule Loc.dummy p = gConstI64Ast b := by simpa [Except.map] using h
    refine ⟨p, rfl, (sameUpToLoc_iff Loc.dummy).mpr ?_⟩
    rw [← hr, relocModule_relocModule]

theorem sourcePrefix (b : BitVec 64) :
    ∃ p, RoundTrip.sourcePrefix (gConstI64 b) = .ok p ∧ SameUpToLoc p (gConstI64Ast b) := by
  obtain ⟨p, hp, hs⟩ := parse_gConstI64 b
  have hps : parseString (gConstI64Text b) = .ok p := by
    simp only [parseString, parseBytes, LexInt.GConstI64Lex.lex_gConstI64Text]
    exact hp
  exact ⟨p, RoundTrip.sourcePrefix_of_stages _ _ _ _ (GlobalConstI64.decompile_gConstI64 b)
    (render_gConstI64Ast b) hps, hs⟩

/-! ## The located template -/

theorem gConstI64AstAt_dummy (b : BitVec 64) :
    gConstI64AstAt b .dummy .dummy = gConstI64Ast b := by
  obtain ⟨h1, h2, h3⟩ := GlobalConstLocated.names_zero
  unfold gConstI64AstAt gConstI64Ast
  simp only [Convert.L, Convert.ident, Convert.mk, Convert.stringAttr, h1, h2, h3]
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

theorem gConstI64AstAt_of_reloc (b : BitVec 64) {p : Module Loc}
    (H : relocModule Loc.dummy p = gConstI64AstAt b .dummy .dummy) :
    ∃ ls gl, p = gConstI64AstAt b ls gl := by
  have hi64 : (ValType.i64 : ValType) = .i32 ∨ ValType.i64 = .i64 ∨ ValType.i64 = .f32 ∨
      ValType.i64 = .f64 := Or.inr (Or.inl rfl)
  rcases p with _ | ⟨⟨d1, l1⟩, _ | ⟨⟨d2, l2⟩, _ | ⟨⟨d3, l3⟩, _ | ⟨f4, p⟩⟩⟩⟩ <;>
    simp only [relocModule, relocLocatedFields, relocLocatedField, gConstI64AstAt, reduceCtorEq,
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
  cases gas with
  | cons _ _ => simp at hgas
  | nil =>
  obtain ⟨lo, lop, li, rfl⟩ := lit_inv b hginit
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
  obtain ⟨ge, gi, rfl⟩ := GlobalConstLocated.get_inv hbody
  exact ⟨⟨l1, le, tl, l3, xl, tl', lv, asp, lo, lop, li⟩, ⟨l2, gxl, ge, gi⟩,
    by simp [gConstI64AstAt, exportRunAt]⟩

theorem gConstI64AstAt_of_sameUpToLoc (b : BitVec 64) {p : Module Loc}
    (h : SameUpToLoc p (gConstI64Ast b)) : ∃ ls gl, p = gConstI64AstAt b ls gl := by
  apply gConstI64AstAt_of_reloc b
  have hd : relocModule Loc.dummy (gConstI64AstAt b .dummy .dummy) =
      gConstI64AstAt b .dummy .dummy := by
    unfold gConstI64AstAt intLitAt64
    split <;> rfl
  rw [← hd, gConstI64AstAt_dummy]
  exact (sameUpToLoc_iff Loc.dummy).mp h

theorem sourcePrefix_located (b : BitVec 64) :
    ∃ ls gl, RoundTrip.sourcePrefix (gConstI64 b) = .ok (gConstI64AstAt b ls gl) := by
  obtain ⟨p, hp, hsame⟩ := sourcePrefix b
  obtain ⟨ls, gl, rfl⟩ := gConstI64AstAt_of_sameUpToLoc b hsame
  exact ⟨ls, gl, hp⟩

theorem parse_located (b : BitVec 64) :
    ∃ ls gl, parseString (gConstI64Text b) = .ok (gConstI64AstAt b ls gl) := by
  obtain ⟨p, hp, hs⟩ := parse_gConstI64 b
  obtain ⟨ls, gl, rfl⟩ := gConstI64AstAt_of_sameUpToLoc b hs
  refine ⟨ls, gl, ?_⟩
  simp only [parseString, parseBytes, LexInt.GConstI64Lex.lex_gConstI64Text]
  exact hp

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64Source
