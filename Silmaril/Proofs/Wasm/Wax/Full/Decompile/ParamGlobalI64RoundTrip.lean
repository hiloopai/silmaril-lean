module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalRoundTrip

@[expose] public section

/-! # Proofs: the defined `i64` constant global round-trips -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip

theorem leafKinds_i64 (b : BitVec 64) :
    leafKinds .i64 2 b = CTreeParse.i64LitKinds (decide (b.toInt < 0)) b := by
  simp only [leafKinds, signedKinds, litNeg, CTreeParse.i64LitKinds, litDigits]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rfl

theorem exprCursor_i64Lit (b : BitVec 64) : ExprCursor (leafKinds .i64 2 b) 6 (litWax .i64 b) := by
  intro ts i k r h
  rw [leafKinds_i64] at h ⊢
  obtain ⟨e, he, hr⟩ := CTreeParse.expr_i64_lit (n := k) h (Or.inl (by simp))
  exact ⟨e, .plain, he, hr⟩

theorem i64GlobalSeg_ok (isMut : Bool) (g : String) (b : BitVec 64) :
    (i64GlobalSeg isMut g b).Ok :=
  fieldSeg_global_ok (exprCursor_i64Lit b) (by simp [leafKinds]; omega)

theorem textSeg_i64Global (isMut : Bool) (g : String) (b : BitVec 64)
    (hg : IdentOk g ':' = true) :
    TextSeg (i64GlobalText isMut g b) (globalToks isMut g .i64 (leafKinds .i64 2 b)) := by
  intro src pre R hX
  obtain ⟨f0, fr, hfl, hf1, hf2⟩ := identOk_head hg
  obtain ⟨k0, kr, hkl⟩ := importKw_head (mutKw isMut)
  obtain ⟨c0, cr, hcl, hc1, hc2⟩ : ∃ c0 cr, leafText .i64 2 b = c0 :: cr ∧ c0 ≠ ' ' ∧ c0 ≠ '\t' :=
    ⟨'(', _, rfl, by decide, by decide⟩
  generalize hK : mutText isMut = kw at hkl
  have hk : ImportKw kw (mutTok isMut) := hK ▸ mutKw isMut
  generalize hSdef : leafText .i64 2 b = S at hcl
  have hT : (i64GlobalText isMut g b).toList = kw.toList ++ ' ' :: g.toList ++
      ':' :: ' ' :: ['i', '6', '4'] ++ ' ' :: '=' :: ' ' :: S ++ [';', '\n'] := by
    simp [i64GlobalText, hK, hSdef, String.toList_append]
  rw [hT] at hX
  let R4 : List Char := S ++ ';' :: '\n' :: R
  let R3 : List Char := ['i', '6', '4'] ++ ' ' :: '=' :: ' ' :: R4
  let R2 : List Char := g.toList ++ ':' :: ' ' :: R3
  let P1 : List Char := pre ++ kw.toList
  let P2 : List Char := P1 ++ [' '] ++ g.toList
  let P3 : List Char := P2 ++ [':', ' '] ++ ['i', '6', '4']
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
    (post := ['6', '4', ' ', '=', ' '] ++ R4) (by rw [e]; simp [P2, P1, R2, R3]) (by decide)
    (by decide)
  have s6 := seg_ident (src := src) (w := "i64") (c := ' ') (pre := P2 ++ [':', ' '])
    (post := '=' :: ' ' :: R4) (by decide) (by rw [e]; simp [P2, P1, R2, R3])
  have s7 := seg_space (src := src) (pre := P3) (d := '=') (post := ' ' :: R4)
    (by rw [e]; simp [P3, P2, P1, R2, R3]) (by decide) (by decide)
  have s8 := seg_fixed (src := src) (s := "=") (t := .equal) (c0 := '=') (rest := []) (c := ' ')
    (pre := P3 ++ [' ']) (post := R4) rfl (by decide) (by rw [e]; simp [P3, P2, P1, R2, R3])
    (by decide) (by decide) (by decide) (by decide) (by simp)
  have s9 := seg_space (src := src) (pre := P3 ++ [' ', '=']) (d := c0)
    (post := cr ++ ';' :: '\n' :: R) (by rw [e]; simp [P3, P2, P1, R2, R3, R4, hcl]) hc1 hc2
  obtain ⟨n10, s10⟩ := seg_leaf .i64 2 b (src := src) (pre := P3 ++ [' ', '=', ' ']) (c := ';')
    (post := '\n' :: R) (by rw [e, hSdef]; simp [P3, P2, P1, R2, R3, R4])
    ⟨Or.inr (Or.inr (Or.inr rfl)), by simp⟩
  have s11 := seg_fixed (src := src) (s := ";") (t := .semi) (c0 := ';') (rest := []) (c := '\n')
    (pre := P4) (post := R) rfl (by decide) (by rw [e]; simp [P4, P3, P2, P1, R2, R3, R4])
    (by decide) (by decide) (by decide) (by decide) (by simp)
  have s12 := RunSeg.skip (step_newline (src := src) (pre := P4 ++ [';']) (post := R)
    (by rw [e]; simp [P4, P3, P2, P1, R2, R3, R4])) (by omega)
  rw [hSdef] at s10
  have hgL : g.toList.length = g.length := String.length_toList
  have hkL : kw.toList.length = kw.length := String.length_toList
  have h3 : "i64".length = 3 := rfl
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
  · have hl : (i64GlobalText isMut g b).length = kw.length + g.length + S.length + 11 := by
      have e1 : (i64GlobalText isMut g b).length = (i64GlobalText isMut g b).toList.length :=
        String.length_toList.symm
      have e2 := congrArg List.length hT
      simp only [List.length_append, List.length_cons, List.length_nil, hgL, hkL] at e2
      omega
    rw [hl]; omega
  · simp [globalToks, SType.name]


theorem render_i64Global (isMut : Bool) (g : String) (b : BitVec 64) :
    Render.field (i64GlobalSeg isMut g b).target.desc = .ok (i64GlobalText isMut g b) := by
  have hl : Render.expr 0 Render.pAssign (litWax .i64 b) =
      .ok (String.ofList (leafText .i64 2 b)) := render_litWax 0 Render.pAssign .i64 b
  cases isMut <;>
  · simp only [i64GlobalSeg, globalSeg, globalTarget, Render.field, Render.attributes,
      Render.valType, SType.full, hl, i64GlobalText, mutText]
    apply congrArg Except.ok
    apply String.ext
    simp [String.toList_append, toString]

theorem ascii_i64Global (isMut : Bool) (g : String) (b : BitVec 64)
    (hg : IdentOk g ':' = true) : ∀ c ∈ (i64GlobalText isMut g b).toList, c.toNat < 128 := by
  have hk : ∀ c ∈ (mutText isMut).toList, c.toNat < 128 := by cases isMut <;> decide
  have hs : ∀ c ∈ (String.ofList (leafText .i64 2 b)).toList, c.toNat < 128 := by
    intro c hc
    simp only [String.toList_ofList, leafText, signedChars, List.mem_cons, List.mem_append]
      at hc
    rcases hc with rfl | (hc | hc) | hc
    · decide
    · split at hc
      · simp at hc; subst hc; decide
      · simp at hc
    · have hd := (decRun_toString b.toInt.natAbs).2 c hc
      simp only [Lex.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hd
      have : c.toNat ≤ 57 := hd.2
      omega
    · revert c; decide
  refine asc_append (asc_append (asc_append (asc_append (asc_append hk ?_) (identOk_ascii hg))
    ?_) hs) ?_ <;> decide

theorem fieldRT_i64Global (isMut : Bool) (g : String) (b : BitVec 64)
    (hg : IdentOk g ':' = true) : FieldRT (i64GlobalSeg isMut g b) (i64GlobalText isMut g b) :=
  ⟨render_i64Global isMut g b, ascii_i64Global isMut g b hg, textSeg_i64Global isMut g b hg,
    i64GlobalSeg_ok isMut g b⟩

open Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse in
/-- One field of the mixed family: an import, or a defined `i32` or `i64` constant global. -/
def MixedRT64 (p : FieldSeg × String) : Prop :=
  MixedRT p ∨
  (∃ isMut g b, IdentOk g ':' = true ∧ p = (i64GlobalSeg isMut g b, i64GlobalText isMut g b))

theorem parseString_render_mixed64 (rts : List (FieldSeg × String))
    (h : ∀ p ∈ rts, MixedRT64 p) :
    ∃ s p, Render.render (rts.map (fun p => p.1.target)) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = rts.map (fun p => p.1.target) := by
  refine parseString_render_fields rts (fun p hp => ?_)
  rcases h p hp with hm | ⟨isMut, g, b, hg, rfl⟩
  · rcases hm with ⟨m, f, t, hf, ht, rfl⟩ | ⟨m, isMut, g, T, hg, rfl⟩ | ⟨isMut, g, b, hg, rfl⟩
    · exact fieldRT_fnImport m f t hf ht
    · exact fieldRT_globalImport m isMut g T hg
    · exact fieldRT_i32Global isMut g b hg
  · exact fieldRT_i64Global isMut g b hg

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip
