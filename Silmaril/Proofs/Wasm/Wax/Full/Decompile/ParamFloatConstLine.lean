module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatConstLine.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSpellingReader.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FlatLineLex.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFlatLineLex
public import Silmaril.Wasm.Binaryen.Toolkit.WatSource

@[expose] public section

/-! # Proofs: a float constant's Wax text line, printed, lexed and parsed, both widths -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FloatConstLine

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FloatConstLine
open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat Silmaril.Wasm.Wax.Full.Target
open Silmaril.Formats.SExpEncoding.Wat.Render

theorem flatAt_fconst (d : Nat) (hd : d ≤ 20) (t : FloatType) (b : BitVec t.width) :
    FlatAt d (.const (fconst t b)) (floatWords (.const (fconst t b))) := by
  have hp := FloatSpellingPrinter.plainWord_spelling t b
  have hl := FloatSpellingPrinter.spelling_len t b
  cases t <;>
  exact
    { shape := rfl
      plain := by simp [fconst, Wat.plain, Wat.const, floatWords, flatText,
        pure, Except.pure]
      ne := by simp [fconst, floatWords]
      words := by
        simp only [fconst, floatWords, List.mem_cons, List.not_mem_nil, or_false]
        rintro w (rfl | rfl)
        · exact ⟨by decide, by decide⟩
        · exact hp
      width := by
        simp only [fconst, floatWords, flatText, String.length_append]
        have : (" " : String).length = 1 := rfl
        have : ("f32.const" : String).length = 9 := rfl
        have : ("f64.const" : String).length = 9 := rfl
        simp only [Wat.margin]
        omega }

theorem flatAtoms_fconst (t : FloatType) (b : BitVec t.width) :
    flatAtoms floatWords [.const (fconst t b)] =
      [.atom (.sym (fconstKw t)), .atom (.sym (FloatSpellingPrinter.spelling t b))] := by
  have hc := FloatSpellingPrinter.classify_spelling t b
  cases t
  · have h1 : classify ['f', '3', '2', '.', 'c', 'o', 'n', 's', 't'] = .sym "f32.const" := by
      decide
    simp [flatAtoms, floatWords, fconst, fconstKw, h1, hc]
  · have h1 : classify ['f', '6', '4', '.', 'c', 'o', 'n', 's', 't'] = .sym "f64.const" := by
      decide
    simp [flatAtoms, floatWords, fconst, fconstKw, h1, hc]

open Silmaril.Wasm.Binaryen.Toolkit.Wat in
theorem plain_fconst (I : Text.Core.IdCtx) (t : FloatType) (b : BitVec t.width) (rest : List SExp) :
    ((Source.plain? I (.atom (.sym (fconstKw t)) ::
      .atom (.sym (FloatSpellingPrinter.spelling t b)) :: rest)).map
      fun p => (p.instruction, p.rest)) = some (.floatConst t b, rest) := by
  have hf := FloatSpellingReader.sourceFloat t b
  obtain ⟨⟨v, pv⟩, hv, e⟩ := Option.map_eq_some_iff.mp hf
  change v = b at e
  subst e
  cases t
  · have eq : Source.plain? I (.atom (.sym "f32.const") ::
        .atom (.sym (FloatSpellingPrinter.spelling .f32 v)) :: rest) =
        (Source.float? .f32 (.atom (.sym (FloatSpellingPrinter.spelling .f32 v)))).bind fun c =>
          some ⟨[.atom (.sym "f32.const"), .atom (.sym (FloatSpellingPrinter.spelling .f32 v))],
            rest, .floatConst .f32 c.1, rfl, .f32Const c.2⟩ := rfl
    simp only [fconstKw]; rw [eq, hv]; rfl
  · have eq : Source.plain? I (.atom (.sym "f64.const") ::
        .atom (.sym (FloatSpellingPrinter.spelling .f64 v)) :: rest) =
        (Source.float? .f64 (.atom (.sym (FloatSpellingPrinter.spelling .f64 v)))).bind fun c =>
          some ⟨[.atom (.sym "f64.const"), .atom (.sym (FloatSpellingPrinter.spelling .f64 v))],
            rest, .floatConst .f64 c.1, rfl, .f64Const c.2⟩ := rfl
    simp only [fconstKw]; rw [eq, hv]; rfl

theorem renderInstrs_fconst (d : Nat) (hd : d ≤ 20) (t : FloatType) (b : BitVec t.width) :
    Wat.renderInstrs [.const (fconst t b)] d = .ok (lineText d t b) := by
  have h := renderInstrs_flat d floatWords [.const (fconst t b)]
    (by intro i hi; simp only [List.mem_singleton] at hi; subst hi; exact flatAt_fconst d hd t b)
  rw [h]
  cases t <;> simp [lineText, floatWords, fconst, fconstKw, flatText]

theorem lex_fconst (d : Nat) (hd : d ≤ 20) (t : FloatType) (b : BitVec t.width)
    (R : Chars) (ts : List Tok) (M : Nat) (hR : ∀ m ≥ M, lexGo .core3 m R = some ts) :
    ∀ m ≥ M + (lineText d t b).length,
      lexGo .core3 m ((lineText d t b).toList ++ R) =
        some (elemToks [.atom (.sym (fconstKw t)), .atom (.sym (FloatSpellingPrinter.spelling t b))]
          ++ ts) := by
  have h := lex_renderInstrs_flat d floatWords [.const (fconst t b)]
    (by intro i hi; simp only [List.mem_singleton] at hi; subst hi; exact flatAt_fconst d hd t b)
    (renderInstrs_fconst d hd t b) R ts M hR
  rw [flatAtoms_fconst] at h
  exact h

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FloatConstLine
