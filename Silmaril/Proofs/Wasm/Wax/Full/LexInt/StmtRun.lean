module

public import Silmaril.Wasm.Wax.Full.LexInt.StmtRun.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.NumModule
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTreeModule
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.CallModule
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.BoundCallModule

@[expose] public section

/-! # Proofs: lex a statement run, and the two `run` module headers around it

* `seg_tail`, `seg_stmts`: the run `s₁;\n    s₂; …` before its last `;`, from each statement's
  `StmtLex` facts. Between statements: `;`, newline and four spaces of trivia.
* `lex_stmtModule`: the parameterless header (`NumModule.lex_numModule`).
* `lex_boundStmtModule`: the two-parameter header (`OpTreeModule.seg_prefix`).
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.LexInt.StmtRun

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree (seg_fixed)
open Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Proofs.DU (ascii)

/-- **Further statements**, each `;\n    s`, before a `;`. -/
theorem seg_tail {src : LexSource} : ∀ (ss : List LexStmt), (∀ s ∈ ss, StmtLex s) →
    ∀ {pre post : List Char},
    src.chars.toList = pre ++ ss.flatMap (fun e => ";\n    ".toList ++ e.text) ++ ';' :: post →
    ∃ n, RunSeg src pre.length
      (pre.length + (ss.flatMap fun e => ";\n    ".toList ++ e.text).length) n
      (ss.flatMap fun e => .semi :: e.kinds)
  | [], _, pre, post, h => ⟨0, by simpa using RunSeg.refl (src := src) pre.length⟩
  | e :: es, hok, pre, post, h => by
    obtain ⟨⟨c0, r, hr, hc1, hc2⟩, -, hseg⟩ := hok e (by simp)
    generalize hX : es.flatMap (fun e => ";\n    ".toList ++ e.text) ++ ';' :: post = X
    obtain ⟨X', hX'⟩ : ∃ X', X = ';' :: X' := by
      cases es with
      | nil => exact ⟨post, by rw [← hX]; simp⟩
      | cons e' es' => exact ⟨_, by rw [← hX]; simp; rfl⟩
    have hT : src.chars.toList =
        pre ++ [';', '\n', ' ', ' ', ' ', ' '] ++ e.text ++ X := by
      rw [h, ← hX]; simp
    have s1 := seg_fixed (src := src) (pre := pre) (s := ";") (t := .semi) (c0 := ';')
      (rest := []) (c := '\n') (post := ' ' :: ' ' :: ' ' :: ' ' :: (e.text ++ X))
      (by decide) (by decide) (by rw [hT]; simp) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have s2 : RunSeg src (pre ++ [';']).length ((pre ++ [';']).length + 1) 1 [] :=
      RunSeg.skip (step_newline (post := ' ' :: ' ' :: ' ' :: ' ' :: (e.text ++ X))
        (by rw [hT]; simp)) (by omega)
    have s3 : RunSeg src (pre ++ [';', '\n']).length ((pre ++ [';', '\n']).length + 4) 1 [] :=
      RunSeg.skip (step_spaces (n := 4) (c := c0) (post := r ++ X)
        (by decide) (by rw [hT, hr]; simp [List.replicate]) hc1 hc2) (by omega)
    obtain ⟨n4, s4⟩ := hseg src (pre ++ [';', '\n', ' ', ' ', ' ', ' ']) X' (by rw [hT, hX'])
    obtain ⟨n5, s5⟩ := seg_tail es (fun s hs => hok s (by simp [hs]))
      (pre := pre ++ [';', '\n', ' ', ' ', ' ', ' '] ++ e.text) (post := post)
      (by rw [h]; simp)
    refine ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 (by simp)) s3 (by simp))
      s4 (by simp)) s5 (by simp; omega)).congr rfl ?_ rfl (by simp)⟩
    simp; omega

/-- **A statement run** before its last `;`. -/
theorem seg_stmts {src : LexSource} (s : LexStmt) (ss : List LexStmt) (hs : StmtLex s)
    (hss : ∀ e ∈ ss, StmtLex e) {pre post : List Char}
    (h : src.chars.toList = pre ++ stmtsLit s ss ++ ';' :: post) :
    ∃ n, RunSeg src pre.length (pre.length + (stmtsLit s ss).length) n (stmtsKinds s ss) := by
  generalize hX : ss.flatMap (fun e => ";\n    ".toList ++ e.text) ++ ';' :: post = X
  obtain ⟨X', hX'⟩ : ∃ X', X = ';' :: X' := by
    cases ss with
    | nil => exact ⟨post, by rw [← hX]; simp⟩
    | cons e' es' => exact ⟨_, by rw [← hX]; simp; rfl⟩
  obtain ⟨n1, s1⟩ := hs.2.2 src pre X' (by rw [h, ← hX', ← hX]; simp [stmtsLit])
  obtain ⟨n2, s2⟩ := seg_tail ss hss (src := src) (pre := pre ++ s.text) (post := post)
    (by rw [h]; simp [stmtsLit])
  exact ⟨_, (RunSeg.seq s1 s2 (by simp)).congr rfl (by simp [stmtsLit]; omega) rfl
    (by simp [stmtsKinds])⟩

theorem stmtsLit_ascii (s : LexStmt) (ss : List LexStmt) (hs : StmtLex s)
    (hss : ∀ e ∈ ss, StmtLex e) : ∀ x ∈ stmtsLit s ss, x.toNat < 128 := by
  intro x hx
  simp only [stmtsLit, List.mem_append, List.mem_flatMap] at hx
  rcases hx with hx | ⟨e, he, hx⟩
  · exact hs.2.1 x hx
  · rcases hx with hx | hx
    · have : ";\n    ".toList.all (·.toNat < 128) = true := by decide
      simpa using List.all_eq_true.mp this x hx
    · exact (hss e he).2.1 x hx

theorem stmtsLit_head (s : LexStmt) (ss : List LexStmt) (hs : StmtLex s) :
    ∃ x0 r, stmtsLit s ss = x0 :: r ∧ x0 ≠ ' ' ∧ x0 ≠ '\t' := by
  obtain ⟨c0, r, hr, h1, h2⟩ := hs.1
  exact ⟨c0, r ++ ss.flatMap (fun e => ";\n    ".toList ++ e.text), by simp [stmtsLit, hr], h1, h2⟩

/-- **The parameterless `run` module** around a statement run. -/
theorem lex_stmtModule (w : String) (hw : NumModule.tyNameOk w = true) (s : LexStmt)
    (ss : List LexStmt) (hs : StmtLex s) (hss : ∀ e ∈ ss, StmtLex e) :
    ∃ ts, lex (String.ofList ((numPrefix w).toList ++ stmtsLit s ss ++ ";\n}\n".toList)).toUTF8 =
      .ok ts ∧ ts.toList.map (·.tok) = constModKinds w (stmtsKinds s ss) :=
  NumModule.lex_numModule w hw (stmtsLit s ss) (stmtsKinds s ss) (stmtsLit_head s ss hs)
    (stmtsLit_ascii s ss hs hss) (fun _ _ _ h => seg_stmts s ss hs hss h)

/-- **The two-parameter `run` module** around a statement run. -/
theorem lex_boundStmtModule (t : Silmaril.Wasm.IntType) (s : LexStmt) (ss : List LexStmt)
    (hs : StmtLex s) (hss : ∀ e ∈ ss, StmtLex e) :
    ∃ ts, lex (String.ofList ((modPrefix t).toList ++ stmtsLit s ss ++ ";\n}\n".toList)).toUTF8 =
      .ok ts ∧ ts.toList.map (·.tok) = boundModKinds t (stmtsKinds s ss ++ [.semi]) := by
  generalize hT : (modPrefix t).toList ++ stmtsLit s ss ++ ";\n}\n".toList = T
  have ha : ascii (String.ofList T).toList = true := by
    rw [String.toList_ofList, ← hT]
    have hp : (modPrefix t).toList.all (fun c => decide (c.toNat < 128)) = true := by
      cases t <;> decide
    refine List.all_eq_true.mpr fun x hx => ?_
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · simpa using List.all_eq_true.mp hp x hx
    · simpa using stmtsLit_ascii s ss hs hss x hx
    · simpa using List.all_eq_true.mp (show ";\n}\n".toList.all (·.toNat < 128) = true by decide)
        x hx
  obtain ⟨d, hdec, hX, -⟩ := Proofs.Wasm.Wax.Full.LexInt.StringLit.decode_ascii ha
  rw [String.toList_ofList] at hX
  have hdsize : d.size = T.length := by rw [← hX]; simp
  simp only [lex, hdec, bind, Except.bind]
  generalize (⟨d.map (·.1), d.map (·.2), (String.ofList T).toUTF8.size⟩ : LexSource) = src at hX ⊢
  subst hT
  obtain ⟨x0, r, hr, hx1, hx2⟩ := stmtsLit_head s ss hs
  have s1 := OpTreeModule.seg_prefix (src := src) t (x0 := x0) (X := r ++ ";\n}\n".toList)
    (by rw [hX, hr]; simp) hx1 hx2
  obtain ⟨n2, s2⟩ := seg_stmts (src := src) s ss hs hss (pre := (modPrefix t).toList)
    (post := "\n}\n".toList) (by rw [hX]; simp)
  have s3 := ManyConst.seg_D (src := src) (pre := (modPrefix t).toList ++ stmtsLit s ss) (X := [])
    (by rw [hX]; simp [ManyConst.FD])
  have sg := RunSeg.seq (RunSeg.seq s1 s2 (OpTreeModule.modPrefix_length t).symm) s3 (by simp)
  have hsize : ((modPrefix t).toList ++ stmtsLit s ss).length + 4 = src.chars.size := by
    rw [← Array.length_toList, hX]; simp; omega
  have hlen : ((modPrefix t).toList ++ stmtsLit s ss ++ ";\n}\n".toList).length =
      (modPrefix t).toList.length + (stmtsLit s ss).length + 4 := by simp; omega
  obtain ⟨ts, hrun, hts⟩ := RunSeg.finish sg hsize (d.size + 1 - (54 + n2 + 4))
  rw [show d.size + 2 = (d.size + 1 - (54 + n2 + 4)) + 1 + (54 + n2 + 4) by
    rw [hdsize, hlen, OpTreeModule.modPrefix_length]; have := sg.1
    simp [OpTreeModule.modPrefix_length] at this; omega]
  refine ⟨ts, hrun, ?_⟩
  rw [hts, Proofs.Wasm.Wax.Full.LexInt.BoundCallModule.prefixKinds_eq]
  simp [boundModKinds]

end Silmaril.Proofs.Wasm.Wax.Full.LexInt.StmtRun
