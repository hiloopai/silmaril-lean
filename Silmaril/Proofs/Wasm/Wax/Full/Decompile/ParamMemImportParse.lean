module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemImportParse.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalParse.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemImportParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain
open Silmaril.Wasm.Wax.Full.Decompile.Param.MemImportParse

private theorem attribute_import {ts : Array LToken} {i n : Nat} {nm : List UInt8} {r : List Token}
    (h : (KL ts).drop i = attrToks nm ++ r) :
    ∃ l₁ l₂, frun (attributeP ts (n + 1 + 1 + 1)) i =
      .ok (Attribute.mk "import" (some (mkI (.string none nm) l₁)) none l₂,
        i + 6) := by
  have h0 : (KL ts).drop i = .sharp :: .lbracket :: .import_ :: .equal ::
      .string nm :: .rbracket :: r := h
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨_, he1⟩ := frun_expect (w := "'#'") h0
  have h1 := fdrop_succ h0
  obtain ⟨_, he2⟩ := frun_expect (w := "'['") h1
  have h2 := fdrop_succ h1
  obtain ⟨_, ha2, _⟩ := frun_advance h2
  have h3 := fdrop_succ h2
  have h4 := fdrop_succ h3
  obtain ⟨l₁, hex⟩ := Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalParse.frun_expr_string (n := n) h4
  have h5 := fdrop_succ h4
  obtain ⟨_, he5⟩ := frun_expect (w := "']'") h5
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i + 1 + 1 + 1 + 1 + 1 + 1)
  refine ⟨l₁, sp, ?_⟩
  simp only [attributeP, frun_bind, hs, he1, he2, frun_peek h2, ha2, frun_accept_yes h3,
    ↓reduceIte, frun_map, hex, frun_peek h5, show (Token.rbracket == Token.comma) = false by decide,
    Bool.false_eq_true, he5, hsp, frun_pure]

private theorem attrs_import {ts : Array LToken} {i n : Nat} {nm : List UInt8}
    {r : List Token} (h : (KL ts).drop i = attrToks nm ++ .memory :: r) :
    ∃ v l, frun (attrList ts (n + 4)) i = .ok ([importAttr nm v l], i + 6) := by
  obtain ⟨v, l, ha⟩ := attribute_import (n := n) h
  have h0 : (KL ts).drop i = .sharp :: ((attrToks nm).tail ++ .memory :: r) := h
  have h6 : (KL ts).drop (i + 6) = .memory :: r := fdrop_add (l := attrToks nm) h
  have hsz : i + 6 < ts.size := by
    have := congrArg List.length h6
    simp [KL] at this; omega
  obtain ⟨m, hm⟩ : ∃ m, ts.size = m + 1 := ⟨ts.size - 1, by omega⟩
  have hrs : ([:ts.size + 1] : Std.Legacy.Range).size = ts.size + 1 := by
    simp [Std.Legacy.Range.size]
  refine ⟨v, l, ?_⟩
  simp only [attrList, frun_bind, Std.Legacy.Range.forIn_eq_forIn_range', hrs]
  rw [hm]
  simp only [List.range'_succ, frun_forIn_cons]
  simp [frun_bind, frun_map, frun_peek h0, ha, frun_peek h6, frun_pure, importAttr, mkI]

private theorem item_mem {ts : Array LToken} {j k : Nat} {nm : List UInt8} {x : String}
    {a : AddrType} {lo : UInt64} {hi : Option UInt64} {r : List Token}
    (h : (KL ts).drop j = attrToks nm ++ (memToks x a lo hi ++ r)) :
    ∃ lx v l sp, frun (importItem ts (k + 5)) j =
      .ok (⟨⟨⟨x, lx⟩, .memory a (some (lo, hi)) none false, [importAttr nm v l]⟩, sp⟩,
        j + (6 + (memToks x a lo hi).length)) := by
  obtain ⟨s, hs⟩ := frun_startPos ts j
  obtain ⟨v, l, hal⟩ := attrs_import (n := k) h
  let i := j + 6
  have hw : (KL ts).drop i = memToks x a lo hi ++ r := fdrop_add (l := attrToks nm) h
  have h0 : (KL ts).drop i = .memory :: .ident x :: .colon :: .ident (atName a) ::
      (limToks lo hi ++ .semi :: r) := by rw [hw]; simp [memToks]
  obtain ⟨ds, hds⟩ := frun_startPos ts i
  obtain ⟨lt0, hpk0, htok0⟩ := frun_tokAt (k := 0) h0 rfl
  obtain ⟨_, ha0, _⟩ := frun_advance h0
  have h1 := fdrop_succ h0
  obtain ⟨lx, hx⟩ := frun_ident h1
  have h2 := fdrop_succ h1
  obtain ⟨_, hc⟩ := frun_expect (w := "':'") h2
  have h3 := fdrop_succ h2
  have hat := frun_addressType h3
  have h4 := fdrop_succ h3
  have hlim := frun_memLimits h4
  have h5 : (KL ts).drop (i + 1 + 1 + 1 + 1 + (limToks lo hi).length) = .semi :: r := by
    have := fdrop_add (l := limToks lo hi) (r := .semi :: r) h4
    simpa [Nat.add_assoc] using this
  have hpk4 : frun (peek ts) (i + 1 + 1 + 1 + 1) = .ok (.lbracket, i + 1 + 1 + 1 + 1) := by
    apply frun_peek (r := (limToks lo hi).tail ++ .semi :: r)
    rw [h4]
    cases hi <;> simp [limToks]
  obtain ⟨_, hsemi⟩ := frun_expect (w := "';'") h5
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i + 1 + 1 + 1 + 1 + (limToks lo hi).length + 1)
  refine ⟨lx, v, l, sp, ?_⟩
  have hlen : i + 1 + 1 + 1 + 1 + (limToks lo hi).length + 1 =
      j + (6 + (memToks x a lo hi).length) := by simp [memToks, i]; omega
  rw [← hlen]
  change frun (attrList ts (k + 4)) j = .ok ([importAttr nm v l], i) at hal
  simp only [importItem, frun_bind, hs, hal, hds, hpk0, htok0, ha0, hx, hc, hat, hpk4,
    beq_self_eq_true, ↓reduceIte, frun_map, hlim, frun_peek h5,
    frun_accept_no (u := .shared) h5 (by simp), Bool.false_eq_true, hsemi, hsp, frun_pure,
    show (Token.semi == Token.pagesize) = false by decide]

theorem memImportSeg_ok (md nm : List UInt8) (x : String) (a : AddrType) (lo : UInt64)
    (hi : Option UInt64) : (memImportSeg md nm x a lo hi).Ok := by
  refine ⟨⟨.import_, _, rfl, by simp, rfl⟩, by simp [memImportSeg, attrToks]; omega, ?_⟩
  intro ts i k r h
  have h0 : (KL ts).drop i = .import_ :: .string md ::
      (attrToks nm ++ (memToks x a lo hi ++ r)) := by simpa [memImportSeg] using h
  obtain ⟨lx, v, l, sp, hd⟩ := item_mem (k := k) (fdrop_succ (fdrop_succ h0))
  obtain ⟨lm, sp', hf⟩ := Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse.moduleField_import
    (k := k + 3) (u := .sharp) (v := .lbracket) h0 (by simp) hd
  have he : i + 1 + 1 + (6 + (memToks x a lo hi).length) =
      i + (memImportSeg md nm x a lo hi).toks.length := by simp [memImportSeg, attrToks]; omega
  rw [he] at hf
  refine ⟨_, hf, ?_⟩
  simp [memImportSeg, importAttr, relocLocatedField, relocField, relocLocated, relocImportDecl,
    relocImportKind, relocIdent, relocAttribute, relocOptInstr, Instr.ofDesc, relocInstr,
    relocDesc, relocHints]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemImportParse
