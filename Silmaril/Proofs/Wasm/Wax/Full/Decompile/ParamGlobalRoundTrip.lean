module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFieldRoundTrip
public import Silmaril.Wasm.Wax.Full.LexInt.Lit.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse.Thms

@[expose] public section

/-! # Proofs: the defined `i32` constant global round-trips -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip

/-! ## Parser: the literal as an expression cursor -/

theorem exprCursor_i32Lit (b : BitVec 32) : ExprCursor (signedKinds b) 4 (litWax .i32 b) := by
  intro ts i k r h
  by_cases hn : b.toInt < 0
  · have hk : signedKinds b = CTreeParse.i32NegLitKinds b := by
      simp [signedKinds, litNeg, hn, CTreeParse.i32NegLitKinds, litDigits]
    rw [hk] at h ⊢
    obtain ⟨e, he, hr⟩ := CTreeParse.expr_i32_neg_lit (n := k) h (Or.inl (by simp)) hn
    exact ⟨e, .plain, by simpa [CTreeParse.i32NegLitKinds] using he, hr⟩
  · have hk : signedKinds b = CTreeParse.i32LitKinds b := by
      simp [signedKinds, litNeg, hn, CTreeParse.i32LitKinds, litDigits]
    rw [hk] at h ⊢
    obtain ⟨e, he, hr⟩ := CTreeParse.expr_i32_lit (n := k + 2) h (Or.inl (by simp)) hn
    exact ⟨e, .plain, by simpa [CTreeParse.i32LitKinds] using he, hr⟩

theorem i32GlobalSeg_ok (isMut : Bool) (g : String) (b : BitVec 32) :
    (i32GlobalSeg isMut g b).Ok :=
  fieldSeg_global_ok (exprCursor_i32Lit b) (by
    by_cases hn : b.toInt < 0 <;> simp [signedKinds, litNeg, hn])

/-! ## Lexer: the global line -/

theorem signedChars_head (b : BitVec 32) :
    ∃ c0 rest, signedChars b = c0 :: rest ∧ c0 ≠ ' ' ∧ c0 ≠ '\t' := by
  have hds := decRun_toString b.toInt.natAbs
  unfold signedChars litDigits
  cases h : (toString b.toInt.natAbs).toList with
  | nil => exact absurd h hds.1
  | cons d ds =>
    have hd : Lex.isDigit d = true := (isDigit_eq d).symm ▸ hds.2 d (by rw [h]; simp)
    split
    · exact ⟨'-', d :: ds, rfl, by decide, by decide⟩
    · refine ⟨d, ds, rfl, ?_, ?_⟩ <;> (rintro rfl; exact absurd hd (by decide))

theorem mutKw (isMut : Bool) : ImportKw (mutText isMut) (mutTok isMut) := by
  cases isMut
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)

theorem textSeg_i32Global (isMut : Bool) (g : String) (b : BitVec 32)
    (hg : IdentOk g ':' = true) :
    TextSeg (i32GlobalText isMut g b) (globalToks isMut g .i32 (signedKinds b)) := by
  intro src pre R hX
  obtain ⟨f0, fr, hfl, hf1, hf2⟩ := identOk_head hg
  obtain ⟨k0, kr, hkl⟩ := importKw_head (mutKw isMut)
  obtain ⟨c0, cr, hcl, hc1, hc2⟩ := signedChars_head b
  generalize hK : mutText isMut = kw at hkl
  have hk : ImportKw kw (mutTok isMut) := hK ▸ mutKw isMut
  generalize hSdef : signedChars b = S at hcl
  have hT : (i32GlobalText isMut g b).toList = kw.toList ++ ' ' :: g.toList ++
      ':' :: ' ' :: ['i', '3', '2'] ++ ' ' :: '=' :: ' ' :: S ++ [';', '\n'] := by
    simp [i32GlobalText, hK, hSdef, String.toList_append]
  rw [hT] at hX
  let R4 : List Char := S ++ ';' :: '\n' :: R
  let R3 : List Char := ['i', '3', '2'] ++ ' ' :: '=' :: ' ' :: R4
  let R2 : List Char := g.toList ++ ':' :: ' ' :: R3
  let P1 : List Char := pre ++ kw.toList
  let P2 : List Char := P1 ++ [' '] ++ g.toList
  let P3 : List Char := P2 ++ [':', ' '] ++ ['i', '3', '2']
  let P4 : List Char := P3 ++ [' ', '=', ' '] ++ S
  have e : src.chars.toList = pre ++ kw.toList ++ ' ' :: R2 := by
    rw [hX]; simp [R2, R3, R4]
  have s1 := seg_kw (src := src) (pre := pre) (post := R2) hk e
  have s2 := seg_space (src := src) (pre := P1) (d := f0) (post := fr ++ ':' :: ' ' :: R3)
    (by rw [e]; simp [P1, R2, hfl]) hf1 hf2
  have s3 := seg_ident (src := src) (w := g) (c := ':') (pre := P1 ++ [' '])
    (post := ' ' :: R3) hg (by rw [e]; simp [P1, R2])
  have s4 := seg_fixed (src := src) (s := ":") (t := .colon) (c0 := ':') (rest := []) (c := ' ')
    (pre := P2) (post := R3) rfl (by decide) (by rw [e]; simp [P2, P1, R2])
    (by decide) (by decide) (by decide) (by decide) (by simp)
  have s5 := seg_space (src := src) (pre := P2 ++ [':']) (d := 'i')
    (post := ['3', '2', ' ', '=', ' '] ++ R4) (by rw [e]; simp [P2, P1, R2, R3]) (by decide)
    (by decide)
  have s6 := seg_ident (src := src) (w := "i32") (c := ' ') (pre := P2 ++ [':', ' '])
    (post := '=' :: ' ' :: R4) (by decide) (by rw [e]; simp [P2, P1, R2, R3])
  have s7 := seg_space (src := src) (pre := P3) (d := '=') (post := ' ' :: R4)
    (by rw [e]; simp [P3, P2, P1, R2, R3]) (by decide) (by decide)
  have s8 := seg_fixed (src := src) (s := "=") (t := .equal) (c0 := '=') (rest := []) (c := ' ')
    (pre := P3 ++ [' ']) (post := R4) rfl (by decide) (by rw [e]; simp [P3, P2, P1, R2, R3])
    (by decide) (by decide) (by decide) (by decide) (by simp)
  have s9 := seg_space (src := src) (pre := P3 ++ [' ', '=']) (d := c0)
    (post := cr ++ ';' :: '\n' :: R) (by rw [e]; simp [P3, P2, P1, R2, R3, R4, hcl]) hc1 hc2
  have s10 := seg_signed b (src := src) (pre := P3 ++ [' ', '=', ' ']) (c := ';')
    (post := '\n' :: R) (by rw [e, hSdef]; simp [P3, P2, P1, R2, R3, R4]) (by decide)
  have s11 := seg_fixed (src := src) (s := ";") (t := .semi) (c0 := ';') (rest := []) (c := '\n')
    (pre := P4) (post := R) rfl (by decide) (by rw [e]; simp [P4, P3, P2, P1, R2, R3, R4])
    (by decide) (by decide) (by decide) (by decide) (by simp)
  have s12 := RunSeg.skip (step_newline (src := src) (pre := P4 ++ [';']) (post := R)
    (by rw [e]; simp [P4, P3, P2, P1, R2, R3, R4])) (by omega)
  rw [hSdef] at s10
  have hgL : g.toList.length = g.length := String.length_toList
  have hkL : kw.toList.length = kw.length := String.length_toList
  have h3 : "i32".length = 3 := rfl
  simp only [P1, P2, P3, P4, List.length_append, List.length_cons, List.length_nil,
    hgL, hkL, h3] at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12
  have hg0 : g.length = fr.length + 1 := by rw [← hgL, hfl]; simp
  have hk0 : kw.length = kr.length + 1 := by rw [← hkL, hkl]; simp
  have hS0 : S.length = cr.length + 1 := by rw [hcl]; simp
  have := RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq
    (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 (by omega)) s3 (by omega)) s4
    (by omega)) s5 (by omega)) s6 (by omega)) s7 (by omega)) s8 (by omega)) s9 (by omega))
    s10 (by omega)) s11 (by omega)) s12 (by omega)
  refine ⟨_, this.congr rfl ?_ rfl ?_⟩
  · have hl : (i32GlobalText isMut g b).length = kw.length + g.length + S.length + 11 := by
      have e1 : (i32GlobalText isMut g b).length = (i32GlobalText isMut g b).toList.length :=
        String.length_toList.symm
      have e2 := congrArg List.length hT
      simp only [List.length_append, List.length_cons, List.length_nil, hgL, hkL] at e2
      omega
    rw [hl]; omega
  · simp [globalToks, SType.name]

/-! ## Render, ASCII, and the contract -/

theorem render_i32Global (isMut : Bool) (g : String) (b : BitVec 32) :
    Render.field (i32GlobalSeg isMut g b).target.desc = .ok (i32GlobalText isMut g b) := by
  have hl : Render.expr 0 Render.pAssign (litWax .i32 b) = .ok (String.ofList (signedChars b)) := by
    have h0 := render_litWax 0 Render.pAssign .i32 b
    have hp : leafText .i32 Render.pAssign b = signedChars b := by
      simp [leafText, leafParen, Render.pAssign]; rfl
    rw [hp] at h0
    exact h0
  cases isMut <;>
  · simp only [i32GlobalSeg, globalSeg, globalTarget, Render.field, Render.attributes,
      Render.valType, SType.full, hl, i32GlobalText, mutText]
    apply congrArg Except.ok
    apply String.ext
    simp [String.toList_append, toString]

theorem ascii_i32Global (isMut : Bool) (g : String) (b : BitVec 32)
    (hg : IdentOk g ':' = true) : ∀ c ∈ (i32GlobalText isMut g b).toList, c.toNat < 128 := by
  have hk : ∀ c ∈ (mutText isMut).toList, c.toNat < 128 := by cases isMut <;> decide
  have hs : ∀ c ∈ (String.ofList (signedChars b)).toList, c.toNat < 128 := by
    intro c hc
    simp only [String.toList_ofList, signedChars, List.mem_append] at hc
    rcases hc with hc | hc
    · split at hc
      · simp at hc; subst hc; decide
      · simp at hc
    · have hd := (decRun_toString b.toInt.natAbs).2 c hc
      simp only [Lex.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hd
      have : c.toNat ≤ 57 := hd.2
      omega
  refine asc_append (asc_append (asc_append (asc_append (asc_append hk ?_) (identOk_ascii hg))
    ?_) hs) ?_ <;> decide

theorem fieldRT_i32Global (isMut : Bool) (g : String) (b : BitVec 32)
    (hg : IdentOk g ':' = true) : FieldRT (i32GlobalSeg isMut g b) (i32GlobalText isMut g b) :=
  ⟨render_i32Global isMut g b, ascii_i32Global isMut g b hg, textSeg_i32Global isMut g b hg,
    i32GlobalSeg_ok isMut g b⟩

/-! ## A mixed definition and import module -/

open Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse in
/-- One field of the mixed family: a function import, a global import, or a defined `i32`
constant global. -/
def MixedRT (p : FieldSeg × String) : Prop :=
  (∃ m f t, IdentOk f ':' = true ∧ IdentOk t ';' = true ∧
    p = (fnImportSeg m f t, fnImportText m f t)) ∨
  (∃ m isMut g T, IdentOk g ':' = true ∧
    p = (globalImportSeg m isMut g T, globalImportText m isMut g T)) ∨
  (∃ isMut g b, IdentOk g ':' = true ∧ p = (i32GlobalSeg isMut g b, i32GlobalText isMut g b))

theorem parseString_render_mixed (rts : List (FieldSeg × String)) (h : ∀ p ∈ rts, MixedRT p) :
    ∃ s p, Render.render (rts.map (fun p => p.1.target)) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = rts.map (fun p => p.1.target) := by
  refine parseString_render_fields rts (fun p hp => ?_)
  rcases h p hp with ⟨m, f, t, hf, ht, rfl⟩ | ⟨m, isMut, g, T, hg, rfl⟩ | ⟨isMut, g, b, hg, rfl⟩
  · exact fieldRT_fnImport m f t hf ht
  · exact fieldRT_globalImport m isMut g T hg
  · exact fieldRT_i32Global isMut g b hg

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip
