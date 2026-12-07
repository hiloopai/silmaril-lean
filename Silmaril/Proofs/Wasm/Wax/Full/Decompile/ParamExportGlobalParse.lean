module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLeafParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse.Thms

@[expose] public section

/-! # Proofs: exported global definitions -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExportGlobalParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalParse

theorem frun_expr_string {ts : Array LToken} {i n : Nat} {bs : List UInt8} {r : List Token}
    (h : (KL ts).drop i = .string bs :: .rbracket :: r) :
    ∃ l, frun (expr ts (n + 1 + 1) 0 false) i = .ok ((mkI (.string none bs) l, .plain), i + 1) := by
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨s', hs'⟩ := frun_startPos ts i
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h rfl
  obtain ⟨lt', ha, _⟩ := frun_advance h
  have hstop := CTreeLeafParse.exprTail_stops_at (n := n) (mp := 0) (s := s)
    (lhs := mkI (.string none bs) lt.loc) (k := .plain) (fdrop_succ h) (Or.inl (by simp))
  refine ⟨lt.loc, ?_⟩
  simp only [expr, operand, frun_bind, hs, hpk, htok, ha, frun_pure, hstop]

theorem frun_attributeP_export {ts : Array LToken} {i n : Nat} {name : String} {r : List Token}
    (h : (KL ts).drop i = exportToks name ++ r) :
    ∃ l₁ l₂, frun (attributeP ts (n + 1 + 1 + 1)) i =
      .ok (Attribute.mk "export" (some (mkI (.string none name.toUTF8.toList) l₁)) none l₂,
        i + 6) := by
  have h0 : (KL ts).drop i = .sharp :: .lbracket :: .ident "export" :: .equal ::
      .string name.toUTF8.toList :: .rbracket :: r := h
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨_, he1⟩ := frun_expect (w := "'#'") h0
  have h1 := fdrop_succ h0
  obtain ⟨_, he2⟩ := frun_expect (w := "'['") h1
  have h2 := fdrop_succ h1
  obtain ⟨_, ha2, _⟩ := frun_advance h2
  have h3 := fdrop_succ h2
  have h4 := fdrop_succ h3
  obtain ⟨l₁, hex⟩ := frun_expr_string (n := n) h4
  have h5 := fdrop_succ h4
  obtain ⟨_, he5⟩ := frun_expect (w := "']'") h5
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i + 1 + 1 + 1 + 1 + 1 + 1)
  refine ⟨l₁, sp, ?_⟩
  simp only [attributeP, frun_bind, hs, he1, he2, frun_peek h2, ha2, frun_accept_yes h3,
    ↓reduceIte, frun_map, hex, frun_peek h5, show (Token.rbracket == Token.comma) = false by decide,
    Bool.false_eq_true, he5, hsp, frun_pure]

theorem frun_attrList_export {ts : Array LToken} {i n : Nat} {name : String} {t : Token}
    {r : List Token} (h : (KL ts).drop i = exportToks name ++ t :: r) (ht : t ≠ .sharp) :
    ∃ a, frun (attrList ts (n + 1 + 1 + 1 + 1)) i = .ok ([a], i + 6) ∧
      relocAttribute Loc.dummy a = Decompile.Convert.stringAttr "export" name := by
  obtain ⟨l₁, l₂, ha⟩ := frun_attributeP_export (n := n) h
  have h0 : (KL ts).drop i = .sharp :: ((exportToks name).tail ++ t :: r) := h
  have h6 : (KL ts).drop (i + 6) = t :: r := fdrop_add (l := exportToks name) h
  have hsz : i + 6 < ts.size := by
    have := congrArg List.length h6
    simp [KL] at this; omega
  obtain ⟨m, hm⟩ : ∃ m, ts.size = m + 1 := ⟨ts.size - 1, by omega⟩
  have hrs : ([:ts.size + 1] : Std.Legacy.Range).size = ts.size + 1 := by
    simp [Std.Legacy.Range.size]
  refine ⟨Attribute.mk "export" (some (mkI (.string none name.toUTF8.toList) l₁)) none l₂, ?_, ?_⟩
  · simp only [attrList, frun_bind, Std.Legacy.Range.forIn_eq_forIn_range', hrs]
    rw [hm]
    simp only [List.range'_succ, frun_forIn_cons]
    simp [frun_bind, frun_map, frun_peek h0, ha, frun_peek h6, ht, frun_pure]
  · simp [relocAttribute, relocOptInstr, Decompile.Convert.stringAttr, Decompile.Convert.mk,
      Decompile.Convert.noLoc, mkI, Instr.ofDesc, Instr.noLoc, relocInstr, relocDesc, relocHints]

theorem frun_definition_global {ts : Array LToken} {i n s : Nat} {isMut : Bool} {x : String}
    {T : SType} {etoks : List Token} {ce : Nat} {et : Instr Loc} {r : List Token}
    {attrs : List Attribute} (he : ExprCursor etoks ce et)
    (h : (KL ts).drop i = globalToks isMut x T etoks ++ r) :
    ∃ lx e sp, frun (definition ts (n + ce + 1) s attrs) i =
        .ok (⟨.global ⟨x, lx⟩ isMut (some T.full) e attrs, sp⟩,
          i + (globalToks isMut x T etoks).length) ∧
      relocInstr Loc.dummy e = et := by
  have h0 : (KL ts).drop i = mutTok isMut :: .ident x :: .colon :: .ident T.name :: .equal ::
      (etoks ++ .semi :: r) := by rw [h]; simp [globalToks]
  obtain ⟨ds, hds⟩ := frun_startPos ts i
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h0 rfl
  obtain ⟨lt', ha, _⟩ := frun_advance h0
  have h1 := fdrop_succ h0
  obtain ⟨lx, hx⟩ := frun_ident h1
  have h2 := fdrop_succ h1
  have h3 := fdrop_succ h2
  have hv := frun_valType h3
  have h4 := fdrop_succ h3
  obtain ⟨leq, heq⟩ := frun_expect (w := "'='") h4
  have h5 := fdrop_succ h4
  obtain ⟨e, kd, hex, hrel⟩ := he ts (i + 1 + 1 + 1 + 1 + 1) n r h5
  have h6 := fdrop_add h5
  obtain ⟨lsemi, hsemi⟩ := frun_expect (w := "';'") h6
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts (if attrs.isEmpty then ds else s)
    (i + 1 + 1 + 1 + 1 + 1 + etoks.length + 1)
  refine ⟨lx, e, sp, ?_, hrel⟩
  have hlen : i + 1 + 1 + 1 + 1 + 1 + etoks.length + 1 =
      i + (globalToks isMut x T etoks).length := by simp [globalToks]; omega
  rw [← hlen]
  have hmt : (mutTok isMut == Token.let_) = isMut := by cases isMut <;> rfl
  cases hA : attrs.isEmpty <;> simp only [hA, Bool.false_eq_true, ↓reduceIte] at hsp <;>
  cases isMut <;>
  · simp only [mutTok] at h0 htok hmt ⊢
    simp only [definition, frun_bind, hds, hpk, htok, ha, hx, frun_accept_yes h2, ↓reduceIte,
      frun_map, hv, heq, hex, hsemi, hA, Bool.false_eq_true, hsp, frun_pure, hmt]

theorem fieldCursor_exportGlobal {name : String} {isMut : Bool} {x : String} {T : SType}
    {etoks : List Token} {ce : Nat} {et : Instr Loc} (he : ExprCursor etoks ce et) :
    FieldCursor (exportGlobalToks name isMut x T etoks) (ce + 5)
      (exportGlobalTarget name isMut x T et) := by
  intro ts i k r h
  have h' : (KL ts).drop i = exportToks name ++ (globalToks isMut x T etoks ++ r) := by
    rw [h, exportGlobalToks, List.append_assoc]
  have hg : (KL ts).drop (i + 6) = globalToks isMut x T etoks ++ r :=
    fdrop_add (l := exportToks name) h'
  have hg0 : (KL ts).drop (i + 6) = mutTok isMut :: (.ident x :: .colon :: .ident T.name ::
      .equal :: (etoks ++ .semi :: r)) := by rw [hg]; simp [globalToks]
  have h0 : (KL ts).drop i = .sharp :: .lbracket :: .ident "export" :: ((exportToks name).drop 3 ++
      (globalToks isMut x T etoks ++ r)) := by rw [h']; rfl
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨lt2, hpk2, htok2⟩ := frun_tokAt (k := 2) h0 rfl
  have hA : (KL ts).drop i = exportToks name ++ mutTok isMut :: (.ident x :: .colon ::
      .ident T.name :: .equal :: (etoks ++ .semi :: r)) := by rw [h']; simp [globalToks]
  obtain ⟨a, hal, hrel_a⟩ := frun_attrList_export (n := k + ce) hA
    (by cases isMut <;> simp [mutTok])
  obtain ⟨lx, e, sp, hdef, hrel⟩ := frun_definition_global (n := k + 3) (s := s) (attrs := [a])
    (he := he) hg
  refine ⟨⟨.global ⟨x, lx⟩ isMut (some T.full) e [a], sp⟩, ?_, ?_⟩
  · have hf : k + (ce + 5) = (k + ce + 1 + 1 + 1 + 1) + 1 := by omega
    have hd : k + 3 + ce + 1 = k + ce + 1 + 1 + 1 + 1 := by omega
    rw [hd] at hdef
    rw [hf]
    have hlen : i + 6 + (globalToks isMut x T etoks).length =
        i + (exportGlobalToks name isMut x T etoks).length := by
      simp [exportGlobalToks, exportToks]; omega
    rw [← hlen]
    simp only [moduleField, frun_bind, hs, frun_peek h0, frun_peek2 h0, hpk2, htok2, hal, hdef,
      frun_pure]
  · simp [relocLocatedField, relocField, exportGlobalTarget, relocIdent, relocValType, hrel,
      hrel_a, SType.full]
    cases T <;> rfl

theorem exportGlobalSeg_ok {name : String} {isMut : Bool} {x : String} {T : SType}
    {etoks : List Token} {ce : Nat} {et : Instr Loc} (he : ExprCursor etoks ce et)
    (hce : ce ≤ 64 * etoks.length) : (exportGlobalSeg name isMut x T etoks ce et).Ok := by
  refine ⟨⟨.sharp, _, rfl, by simp, rfl⟩, ?_, fieldCursor_exportGlobal he⟩
  simp [exportGlobalSeg, exportGlobalToks, exportToks, globalToks]; omega

theorem exportF64GlobalSeg_ok (name : String) (isMut : Bool) (x : String) (neg : Bool)
    (mag : String) :
    (exportGlobalSeg name isMut x .f64 (LexInt.floatSignedKinds neg mag) 4
      (signedFloat neg mag)).Ok :=
  exportGlobalSeg_ok (exprCursor_float_signed neg mag)
    (by cases neg <;> simp [LexInt.floatSignedKinds])

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExportGlobalParse
