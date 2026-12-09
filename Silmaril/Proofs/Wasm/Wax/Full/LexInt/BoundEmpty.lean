module

public import Silmaril.Wasm.Wax.Full.LexInt.BoundEmpty.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTreeModule
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.BoundCallModule

@[expose] public section

/-! # Proofs: lex the two-parameter `run` module with an empty body

`seg_emptyMod`: the two-parameter header through `{`, shared with `OpTreeModule.seg_prefix` via
`OpTreeModule.seg_headBrace_*` (here before `}`), then `}` and the newline. `lex_boundEmpty`: the
whole text, then the end of file.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.LexInt.BoundEmpty

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps Silmaril.Proofs.Wasm.Wax.Full.LexInt.ConstLex
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTreeModule (prefixKinds)
open Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Proofs.DU (ascii)

theorem boundEmptyText_toList (t : Silmaril.Wasm.IntType) :
    (boundEmptyText t).toList = OpTreeModule.headBrace t ++ ['}', '\n'] := by
  cases t <;> decide

/-- The shared header through `{` (`OpTreeModule.seg_headBrace_*`, before `}`), then `}` and
the newline. -/
theorem seg_emptyMod (t : Silmaril.Wasm.IntType) {src : LexSource}
    (hX : src.chars.toList = (boundEmptyText t).toList) :
    RunSeg src 0 92 54 (prefixKinds t ++ [.rbrace]) := by
  rw [boundEmptyText_toList] at hX
  have hh : (OpTreeModule.headBrace t).length = 90 := by cases t <;> decide
  have s1 : RunSeg src 0 90 52 (prefixKinds t) := by
    cases t
    · exact OpTreeModule.seg_headBrace_i32 (pre := []) (c := '}') (X := ['\n'])
        (by rw [hX]; simp) (.inr rfl)
    · exact OpTreeModule.seg_headBrace_i64 (pre := []) (c := '}') (X := ['\n'])
        (by rw [hX]; simp) (.inr rfl)
  have s2 := Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree.seg_fixed (src := src)
    (pre := OpTreeModule.headBrace t) (s := "}") (t := .rbrace) (c0 := '}') (rest := [])
    (c := '\n') (post := []) (by decide) (by decide) (by rw [hX]; simp) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have s3 : RunSeg src (OpTreeModule.headBrace t ++ ['}']).length
      ((OpTreeModule.headBrace t ++ ['}']).length + 1) 1 [] :=
    RunSeg.skip (step_newline (post := []) (by rw [hX]; simp)) (by omega)
  exact (RunSeg.seq (RunSeg.seq s1 s2 (by simp [hh])) s3 (by simp)).congr rfl (by simp [hh])
    rfl (by simp)

/-- **The two-parameter `run` module with an empty body.** -/
theorem lex_boundEmpty (t : Silmaril.Wasm.IntType) :
    ∃ ts, lex (boundEmptyText t).toUTF8 = .ok ts ∧
      ts.toList.map (·.tok) = boundModKinds t [] := by
  have ha : ascii (boundEmptyText t).toList = true := by cases t <;> decide
  obtain ⟨d, hdec, hX, -⟩ := Proofs.Wasm.Wax.Full.LexInt.StringLit.decode_ascii ha
  have hlen : (boundEmptyText t).toList.length = 92 := by cases t <;> decide
  have hdsize : d.size = 92 := by rw [← hlen, ← hX]; simp
  simp only [lex, hdec, bind, Except.bind]
  generalize (⟨d.map (·.1), d.map (·.2), (boundEmptyText t).toUTF8.size⟩ : LexSource) = src at hX ⊢
  have s := seg_emptyMod t (src := src) hX
  have hsize : 92 = src.chars.size := by rw [← Array.length_toList, hX, hlen]
  obtain ⟨ts, hrun, hts⟩ := RunSeg.finish s hsize (d.size + 1 - 54)
  rw [show d.size + 2 = (d.size + 1 - 54) + 1 + 54 by omega]
  refine ⟨ts, hrun, ?_⟩
  rw [hts, Proofs.Wasm.Wax.Full.LexInt.BoundCallModule.prefixKinds_eq]
  simp [boundModKinds]

end Silmaril.Proofs.Wasm.Wax.Full.LexInt.BoundEmpty
