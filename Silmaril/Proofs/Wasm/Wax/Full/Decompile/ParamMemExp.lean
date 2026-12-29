module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemExp.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMemPlain
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamExportGlobalParse
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamExportGlobalRoundTrip

@[expose] public section

/-! # Proofs: one exported plain memory field round-trips through render, lex and parse -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemExp

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse Silmaril.Wasm.Wax.Full.Lex
open Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain
open Silmaril.Wasm.Wax.Full.Decompile.Param.MemExp
open Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalParse (exportToks)
open Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalRoundTrip (exportText)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemPlain
  (frun_addressType frun_memLimits textSeg_mem ascii_mem memName_zero identOk_m0)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExportGlobalParse (frun_attrList_export)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExportGlobalRoundTrip (seg_exportLine)
open Silmaril.Wasm.Wax.Full.Decompile (Convert.memField Convert.exportAttrs)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip (asc_append)

/-! ## Parse -/

/-- Production `definition` reads the memory line with any non-empty attribute list. -/
theorem frun_definition_mem {ts : Array LToken} {i n s : Nat} {x : String} {a : AddrType}
    {lo : UInt64} {hi : Option UInt64} {attrs : List Attribute} {r : List Token}
    (h : (KL ts).drop i = memToks x a lo hi ++ r) (hA : attrs ≠ []) :
    ∃ lx sp, frun (definition ts (n + 1) s attrs) i =
      .ok (⟨.memory ⟨x, lx⟩ a (some (lo, hi)) none false [] attrs, sp⟩,
        i + (memToks x a lo hi).length) := by
  have h0 : (KL ts).drop i = .memory :: .ident x :: .colon :: .ident (atName a) ::
      (limToks lo hi ++ .semi :: r) := by rw [h]; simp [memToks]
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
  obtain ⟨_, hsemi⟩ := frun_expect (w := "';' or '{'") h5
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i + 1 + 1 + 1 + 1 + (limToks lo hi).length + 1)
  have hE : attrs.isEmpty = false := by cases attrs <;> simp_all
  refine ⟨lx, sp, ?_⟩
  have hlen : i + 1 + 1 + 1 + 1 + (limToks lo hi).length + 1 =
      i + (memToks x a lo hi).length := by simp [memToks]; omega
  rw [← hlen]
  simp only [definition, frun_bind, hds, hpk0, htok0, ha0, hx, hc, hat, hpk4,
    beq_self_eq_true, ↓reduceIte, frun_map, hlim, frun_peek h5,
    frun_accept_no (u := .shared) h5 (by simp), frun_accept_no (u := .lbrace) h5 (by simp),
    Bool.false_eq_true, hsemi, hE, hsp, frun_pure,
    show (Token.semi == Token.pagesize) = false by decide]

/-- **The exported memory**, read by production `moduleField` at every fuel of at least `5`,
whatever follows. -/
theorem fieldCursor_memExp (name x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64) :
    FieldCursor (memExpToks name x a lo hi) 5 (memExpTarget name x a lo hi) := by
  intro ts i k r h
  have h' : (KL ts).drop i = exportToks name ++ (memToks x a lo hi ++ r) := by
    rw [h, memExpToks, List.append_assoc]
  have hm : (KL ts).drop (i + 6) = memToks x a lo hi ++ r := fdrop_add (l := exportToks name) h'
  have h0 : (KL ts).drop i = .sharp :: .lbracket :: .ident "export" :: ((exportToks name).drop 3 ++
      (memToks x a lo hi ++ r)) := by rw [h']; rfl
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨lt2, hpk2, htok2⟩ := frun_tokAt (k := 2) h0 rfl
  have hA : (KL ts).drop i = exportToks name ++ .memory :: (.ident x :: .colon ::
      .ident (atName a) :: (limToks lo hi ++ .semi :: r)) := by rw [h']; simp [memToks]
  obtain ⟨at0, hal, hrel_a⟩ := frun_attrList_export (n := k) hA (by simp)
  obtain ⟨lx, sp, hdef⟩ := frun_definition_mem (n := k + 3) (s := s) (attrs := [at0]) hm
    (by simp)
  refine ⟨⟨.memory ⟨x, lx⟩ a (some (lo, hi)) none false [] [at0], sp⟩, ?_, ?_⟩
  · have hf : k + 5 = (k + 1 + 1 + 1 + 1) + 1 := by omega
    have hd : k + 3 + 1 = k + 1 + 1 + 1 + 1 := by omega
    rw [hd] at hdef
    rw [hf]
    have hlen : i + 6 + (memToks x a lo hi).length = i + (memExpToks name x a lo hi).length := by
      simp [memExpToks, exportToks]; omega
    rw [← hlen]
    simp only [moduleField, frun_bind, hs, frun_peek h0, frun_peek2 h0, hpk2, htok2, hal, hdef,
      frun_pure]
  · simp [relocLocatedField, relocField, memExpTarget, relocIdent, hrel_a]

theorem memExpSeg_ok (name x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64) :
    (memExpSeg name x a lo hi).Ok :=
  ⟨⟨.sharp, _, rfl, by simp, rfl⟩, by simp [memExpSeg, memExpToks, exportToks, memToks]; omega,
    fieldCursor_memExp name x a lo hi⟩

/-! ## Lex -/

/-- **The exported memory text** is a context-free lexer segment, for any export name. -/
theorem textSeg_memExp (name x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64)
    (hx : IdentOk x ':' = true) :
    TextSeg (memExpText name x a lo hi) (memExpToks name x a lo hi) := by
  intro src pre X hX
  have hT : (memExpText name x a lo hi).toList =
      (exportText name).toList ++ (memText x a lo hi).toList := by
    simp [memExpText, String.toList_append]
  rw [hT] at hX
  obtain ⟨n1, s1⟩ := seg_exportLine (src := src) name (pre := pre)
    (X := (memText x a lo hi).toList ++ X) (by rw [hX]; simp)
  obtain ⟨n2, s2⟩ := textSeg_mem x a lo hi hx src (pre ++ (exportText name).toList) X
    (by rw [hX]; simp)
  have hEL : (exportText name).toList.length = (exportText name).length := String.length_toList
  simp only [List.length_append, hEL] at s2
  refine ⟨_, (RunSeg.seq s1 s2 rfl).congr rfl ?_ rfl (by simp [memExpToks])⟩
  have e2 := congrArg List.length hT
  simp only [String.length_toList, List.length_append] at e2
  omega

/-! ## Render -/

theorem render_memExp (name x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64) :
    Render.field (memExpTarget name x a lo hi).desc = .ok (memExpText name x a lo hi) := by
  have ha : Render.attr (Decompile.Convert.stringAttr "export" name) =
      .ok ("#[export = " ++ Render.stringLit name.toUTF8.toList ++ "]") := by
    simp [Render.attr, Decompile.Convert.stringAttr, Decompile.Convert.mk, Instr.noLoc,
      Instr.ofDesc, Render.expr, Render.desc, toString]
    rfl
  cases a <;> cases hi <;>
  · simp only [memExpTarget, Render.field, Render.attributes, List.mapM_cons, List.mapM_nil, ha]
    apply congrArg Except.ok
    apply String.ext
    simp [memExpText, exportText, memText, limText, atName, String.toList_append, toString]

/-! ## ASCII and the contract -/

theorem ascii_memExp (name x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64)
    (hx : IdentOk x ':' = true) : ∀ c ∈ (memExpText name x a lo hi).toList, c.toNat < 128 :=
  asc_append (asc_append (asc_append (by decide) (StringLit.stringLit_ascii _)) (by decide))
    (ascii_mem x a lo hi hx)

/-- **The field round-trip contract of the exported memory.** -/
theorem fieldRT_memExp (name x : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64)
    (hx : IdentOk x ':' = true) : FieldRT (memExpSeg name x a lo hi) (memExpText name x a lo hi) :=
  ⟨render_memExp name x a lo hi, ascii_memExp name x a lo hi hx, textSeg_memExp name x a lo hi hx,
    memExpSeg_ok name x a lo hi⟩

/-- **A one-field module, source side.** -/
theorem parseString_render_memExp (name x : String) (a : AddrType) (lo : UInt64)
    (hi : Option UInt64) (hx : IdentOk x ':' = true) :
    ∃ s p, Render.render [memExpTarget name x a lo hi] = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = [memExpTarget name x a lo hi] :=
  FieldRoundTrip.parseString_render_fields [(memExpSeg name x a lo hi, memExpText name x a lo hi)]
    (fun p hp => by
      simp only [List.mem_singleton] at hp
      subst hp
      exact fieldRT_memExp name x a lo hi hx)

/-! ## The production field -/

/-- Production `Convert.memField` writes `memExpMod mt name`'s memory as `memExpModTarget mt name`:
the export name is carried verbatim, and the attribute points at memory index `0`. -/
theorem memField_memExpMod (mt : Silmaril.Wasm.MemoryType) (name : String) :
    Convert.memField (memExpMod mt name) 0 mt = memExpModTarget mt name := by
  obtain ⟨a, ⟨lo, hi⟩⟩ := mt
  cases a <;>
  · simp only [Convert.memField, memName_zero, memExpModTarget, memExpTarget, waxAddr,
      Convert.exportAttrs, memExpMod]
    rfl

theorem parseString_render_memExpMod (mt : Silmaril.Wasm.MemoryType) (name : String) :
    ∃ s p, Render.render [memExpModTarget mt name] = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = [memExpModTarget mt name] :=
  parseString_render_memExp name "m_0" _ _ _ identOk_m0

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemExp
