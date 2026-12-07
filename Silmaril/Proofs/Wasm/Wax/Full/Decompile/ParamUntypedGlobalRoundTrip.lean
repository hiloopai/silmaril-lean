module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.UntypedGlobalRoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.UntypedGlobalParse.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalRoundTrip

@[expose] public section

/-! # Proofs: the untyped `i32` literal global round-trips -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.UntypedGlobalRoundTrip

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.UntypedGlobalParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.UntypedGlobalRoundTrip
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip

theorem textSeg_untypedI32Global (isMut : Bool) (g : String) (b : BitVec 32)
    (hg : IdentOk g ' ' = true) :
    TextSeg (untypedI32GlobalText isMut g b) (untypedGlobalToks isMut g (signedKinds b)) := by
  intro src pre R hX
  obtain ⟨f0, fr, hfl, hf1, hf2⟩ := identOk_head hg
  obtain ⟨k0, kr, hkl⟩ := importKw_head (GlobalRoundTrip.mutKw isMut)
  obtain ⟨c0, cr, hcl, hc1, hc2⟩ := GlobalRoundTrip.signedChars_head b
  generalize hK : mutText isMut = kw at hkl
  have hk : ImportKw kw (mutTok isMut) := hK ▸ GlobalRoundTrip.mutKw isMut
  generalize hSdef : signedChars b = S at hcl
  have hT : (untypedI32GlobalText isMut g b).toList = kw.toList ++ ' ' :: g.toList ++
      ' ' :: '=' :: ' ' :: S ++ [';', '\n'] := by
    simp [untypedI32GlobalText, hK, hSdef, String.toList_append]
  rw [hT] at hX
  let R4 : List Char := S ++ ';' :: '\n' :: R
  let R2 : List Char := g.toList ++ ' ' :: '=' :: ' ' :: R4
  let P1 : List Char := pre ++ kw.toList
  let P2 : List Char := P1 ++ [' '] ++ g.toList
  let P4 : List Char := P2 ++ [' ', '=', ' '] ++ S
  have e : src.chars.toList = pre ++ kw.toList ++ ' ' :: R2 := by
    rw [hX]; simp [R2, R4]
  have s1 := seg_kw (src := src) (pre := pre) (post := R2) hk e
  have s2 := seg_space (src := src) (pre := P1) (d := f0) (post := fr ++ ' ' :: '=' :: ' ' :: R4)
    (by rw [e]; simp [P1, R2, hfl]) hf1 hf2
  have s3 := seg_ident (src := src) (w := g) (c := ' ') (pre := P1 ++ [' '])
    (post := '=' :: ' ' :: R4) hg (by rw [e]; simp [P1, R2])
  have s7 := seg_space (src := src) (pre := P2) (d := '=') (post := ' ' :: R4)
    (by rw [e]; simp [P2, P1, R2]) (by decide) (by decide)
  have s8 := seg_fixed (src := src) (s := "=") (t := .equal) (c0 := '=') (rest := []) (c := ' ')
    (pre := P2 ++ [' ']) (post := R4) rfl (by decide) (by rw [e]; simp [P2, P1, R2])
    (by decide) (by decide) (by decide) (by decide) (by simp)
  have s9 := seg_space (src := src) (pre := P2 ++ [' ', '=']) (d := c0)
    (post := cr ++ ';' :: '\n' :: R) (by rw [e]; simp [P2, P1, R2, R4, hcl]) hc1 hc2
  have s10 := seg_signed b (src := src) (pre := P2 ++ [' ', '=', ' ']) (c := ';')
    (post := '\n' :: R) (by rw [e, hSdef]; simp [P2, P1, R2, R4]) (by decide)
  have s11 := seg_fixed (src := src) (s := ";") (t := .semi) (c0 := ';') (rest := []) (c := '\n')
    (pre := P4) (post := R) rfl (by decide) (by rw [e]; simp [P4, P2, P1, R2, R4])
    (by decide) (by decide) (by decide) (by decide) (by simp)
  have s12 := RunSeg.skip (step_newline (src := src) (pre := P4 ++ [';']) (post := R)
    (by rw [e]; simp [P4, P2, P1, R2, R4])) (by omega)
  rw [hSdef] at s10
  have hgL : g.toList.length = g.length := String.length_toList
  have hkL : kw.toList.length = kw.length := String.length_toList
  simp only [P1, P2, P4, List.length_append, List.length_cons, List.length_nil,
    hgL, hkL] at s1 s2 s3 s7 s8 s9 s10 s11 s12
  have hg0 : g.length = fr.length + 1 := by rw [← hgL, hfl]; simp
  have hk0 : kw.length = kr.length + 1 := by rw [← hkL, hkl]; simp
  have hS0 : S.length = cr.length + 1 := by rw [hcl]; simp
  have := RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq
    (RunSeg.seq s1 s2 (by omega)) s3 (by omega)) s7 (by omega)) s8 (by omega)) s9 (by omega))
    s10 (by omega)) s11 (by omega)) s12 (by omega)
  refine ⟨_, this.congr rfl ?_ rfl ?_⟩
  · have hl : (untypedI32GlobalText isMut g b).length = kw.length + g.length + S.length + 6 := by
      have e1 : (untypedI32GlobalText isMut g b).length =
          (untypedI32GlobalText isMut g b).toList.length := String.length_toList.symm
      have e2 := congrArg List.length hT
      simp only [List.length_append, List.length_cons, List.length_nil, hgL, hkL] at e2
      omega
    rw [hl]; omega
  · simp [untypedGlobalToks]

theorem render_untypedI32Global (isMut : Bool) (g : String) (b : BitVec 32) :
    Render.field (untypedI32GlobalSeg isMut g b).target.desc =
      .ok (untypedI32GlobalText isMut g b) := by
  have hl : Render.expr 0 Render.pAssign (litWax .i32 b) = .ok (String.ofList (signedChars b)) := by
    have h0 := render_litWax 0 Render.pAssign .i32 b
    have hp : leafText .i32 Render.pAssign b = signedChars b := by
      simp [leafText, leafParen, Render.pAssign]; rfl
    rw [hp] at h0
    exact h0
  cases isMut <;>
  · simp only [untypedI32GlobalSeg, untypedGlobalSeg, untypedGlobalTarget, Render.field,
      Render.attributes, hl, untypedI32GlobalText, mutText]
    apply congrArg Except.ok
    apply String.ext
    simp [String.toList_append, toString]

theorem ascii_untypedI32Global (isMut : Bool) (g : String) (b : BitVec 32)
    (hg : IdentOk g ' ' = true) :
    ∀ c ∈ (untypedI32GlobalText isMut g b).toList, c.toNat < 128 := by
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

theorem fieldRT_untypedI32Global (isMut : Bool) (g : String) (b : BitVec 32)
    (hg : IdentOk g ' ' = true) :
    FieldRT (untypedI32GlobalSeg isMut g b) (untypedI32GlobalText isMut g b) :=
  ⟨render_untypedI32Global isMut g b, ascii_untypedI32Global isMut g b hg,
    textSeg_untypedI32Global isMut g b hg, untypedI32GlobalSeg_ok isMut g b⟩

theorem parseString_render_mixedUntyped (rts : List (FieldSeg × String))
    (h : ∀ p ∈ rts, FieldRT p.1 p.2 ∨
      ∃ isMut g b, IdentOk g ' ' = true ∧
        p = (untypedI32GlobalSeg isMut g b, untypedI32GlobalText isMut g b)) :
    ∃ s p, Render.render (rts.map (fun p => p.1.target)) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = rts.map (fun p => p.1.target) := by
  refine FieldRoundTrip.parseString_render_fields rts (fun p hp => ?_)
  rcases h p hp with hrt | ⟨isMut, g, b, hg, rfl⟩
  · exact hrt
  · exact fieldRT_untypedI32Global isMut g b hg

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.UntypedGlobalRoundTrip
