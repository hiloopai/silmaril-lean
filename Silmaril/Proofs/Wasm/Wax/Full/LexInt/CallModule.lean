module

public import Silmaril.Wasm.Wax.Full.LexInt.CallModule.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.Call
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.NumModule

@[expose] public section

/-! # Proofs: lex a `run` module whose body is generated flat call statements

* `text_ascii`: generated call text is ASCII;
* `seg_rest`: each further statement `;\n    f_j(…)` is `;`, newline and indentation trivia, then
  the call (`Call.seg_gen`), before a `;`;
* `lex_callModule`: the whole module, through `NumModule.lex_numModule`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.LexInt.CallModule

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Call
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree (seg_fixed)
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.NumModule (NP1 NP2 tyNameOk tyName_head seg_NP1 seg_NP2
  seg_tyName)
open Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Proofs.DU (ascii)

theorem toString_ascii (j : Nat) : ∀ c ∈ (toString j).toList, c.toNat < 128 :=
  fun c hc => (digit_facts ((decRun_toString j).2 c hc)).2.1

mutual
theorem text_ascii : ∀ (g : GenCall), ∀ c ∈ g.text, c.toNat < 128
  | .var k, c, hc => by
    rw [GenCall.text, localName_toList'] at hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | hc
    · decide
    · decide
    · exact toString_ascii k c hc
  | .call j args, c, hc => by
    rw [GenCall.text, funcName_toList] at hc
    simp only [List.cons_append, List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | rfl | hc | rfl | hc | hc
    · decide
    · decide
    · exact toString_ascii j c hc
    · decide
    · exact argsText_ascii args c hc
    · simp at hc; subst hc; decide

theorem argsText_ascii : ∀ (as : List GenCall), ∀ c ∈ GenCall.argsText as, c.toNat < 128
  | [], c, hc => by simp [GenCall.argsText] at hc
  | [a], c, hc => by
    simp only [GenCall.argsText] at hc
    exact text_ascii a c hc
  | a :: b :: r, c, hc => by
    simp only [GenCall.argsText, List.mem_append, List.mem_cons] at hc
    rcases hc with hc | rfl | rfl | hc
    · exact text_ascii a c hc
    · decide
    · decide
    · exact argsText_ascii (b :: r) c hc
end

theorem flatCall_head (c : FlatCall) : ∃ r, (flatCall c).text = 'f' :: r := by
  obtain ⟨r, h⟩ := text_head (flatCall c)
  rcases h with h | h
  · simp [flatCall, GenCall.text, funcName_toList] at h
  · exact ⟨r, h⟩

/-- **Further statements**, each `;\n    f_j(…)`, before a `;`. -/
theorem seg_rest {src : LexSource} : ∀ (cs : List FlatCall) {pre post : List Char},
    src.chars.toList = pre ++ cs.flatMap (fun e => ";\n    ".toList ++ (flatCall e).text) ++
      ';' :: post →
    ∃ n, RunSeg src pre.length
      (pre.length + (cs.flatMap fun e => ";\n    ".toList ++ (flatCall e).text).length) n
      (cs.flatMap fun e => .semi :: (flatCall e).kinds)
  | [], pre, post, h => ⟨0, by simpa using RunSeg.refl (src := src) pre.length⟩
  | e :: es, pre, post, h => by
    obtain ⟨r, hr⟩ := flatCall_head e
    generalize hX : es.flatMap (fun e => ";\n    ".toList ++ (flatCall e).text) ++ ';' :: post = X
    obtain ⟨X', hX'⟩ : ∃ X', X = ';' :: X' := by
      cases es with
      | nil => exact ⟨post, by rw [← hX]; simp⟩
      | cons e' es' => exact ⟨_, by rw [← hX]; simp; rfl⟩
    have hT : src.chars.toList =
        pre ++ [';', '\n', ' ', ' ', ' ', ' '] ++ (flatCall e).text ++ X := by
      rw [h, ← hX]; simp
    have s1 := seg_fixed (src := src) (pre := pre) (s := ";") (t := .semi) (c0 := ';')
      (rest := []) (c := '\n') (post := ' ' :: ' ' :: ' ' :: ' ' :: ((flatCall e).text ++ X))
      (by decide) (by decide) (by rw [hT]; simp) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have s2 : RunSeg src (pre ++ [';']).length ((pre ++ [';']).length + 1) 1 [] :=
      RunSeg.skip (step_newline (post := ' ' :: ' ' :: ' ' :: ' ' :: ((flatCall e).text ++ X))
        (by rw [hT]; simp)) (by omega)
    have s3 : RunSeg src (pre ++ [';', '\n']).length ((pre ++ [';', '\n']).length + 4) 1 [] :=
      RunSeg.skip (step_spaces (n := 4) (c := 'f') (post := r ++ X)
        (by decide) (by rw [hT, hr]; simp [List.replicate]) (by decide) (by decide)) (by omega)
    obtain ⟨n4, s4⟩ := seg_gen (flatCall e) (src := src)
      (pre := pre ++ [';', '\n', ' ', ' ', ' ', ' '])
      (c := ';') (post := X') (by rw [hT, hX']) (.inr (.inr (.inr rfl)))
    obtain ⟨n5, s5⟩ := seg_rest es (src := src)
      (pre := pre ++ [';', '\n', ' ', ' ', ' ', ' '] ++ (flatCall e).text) (post := post)
      (by rw [h]; simp)
    refine ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 (by simp)) s3 (by simp))
      s4 (by simp)) s5 (by simp; omega)).congr rfl ?_ rfl (by simp)⟩
    simp; omega

theorem seg_lit {src : LexSource} (c : FlatCall) (cs : List FlatCall) {pre post : List Char}
    (h : src.chars.toList = pre ++ callLit c cs ++ ';' :: post) :
    ∃ n, RunSeg src pre.length (pre.length + (callLit c cs).length) n (callLitKinds c cs) := by
  generalize hX : cs.flatMap (fun e => ";\n    ".toList ++ (flatCall e).text) ++ ';' :: post = X
  obtain ⟨X', hX'⟩ : ∃ X', X = ';' :: X' := by
    cases cs with
    | nil => exact ⟨post, by rw [← hX]; simp⟩
    | cons e' es' => exact ⟨_, by rw [← hX]; simp; rfl⟩
  obtain ⟨n1, s1⟩ := seg_gen (flatCall c) (src := src) (pre := pre) (c := ';') (post := X')
    (by rw [h, ← hX', ← hX]; simp [callLit]) (.inr (.inr (.inr rfl)))
  obtain ⟨n2, s2⟩ := seg_rest cs (src := src) (pre := pre ++ (flatCall c).text) (post := post)
    (by rw [h]; simp [callLit])
  exact ⟨_, (RunSeg.seq s1 s2 (by simp)).congr rfl (by simp [callLit]; omega) rfl
    (by simp [callLitKinds])⟩

theorem callLit_ascii (c : FlatCall) (cs : List FlatCall) : ∀ x ∈ callLit c cs, x.toNat < 128 := by
  intro x hx
  simp only [callLit, List.mem_append, List.mem_flatMap] at hx
  rcases hx with hx | ⟨e, -, hx⟩
  · exact text_ascii _ x hx
  · rcases hx with hx | hx
    · have : ";\n    ".toList.all (·.toNat < 128) = true := by decide
      simpa using List.all_eq_true.mp this x hx
    · exact text_ascii _ x hx

/-- **The `run` module with call statements**, for a result-type name `w` that passes
`tyNameOk`. -/
theorem lex_callModule (w : String) (hw : NumModule.tyNameOk w = true) (c : FlatCall)
    (cs : List FlatCall) :
    ∃ ts, lex (String.ofList ((numPrefix w).toList ++ callLit c cs ++ ";\n}\n".toList)).toUTF8 =
      .ok ts ∧ ts.toList.map (·.tok) = constModKinds w (callLitKinds c cs) := by
  obtain ⟨r, hr⟩ := flatCall_head c
  refine NumModule.lex_numModule w hw (callLit c cs) (callLitKinds c cs)
    ⟨'f', r ++ cs.flatMap (fun e => ";\n    ".toList ++ (flatCall e).text), by simp [callLit, hr],
      by decide, by decide⟩ (callLit_ascii c cs) (fun src pre post h => seg_lit c cs h)

theorem tyNameOk_st : ∀ st : Fragment.ParseGrammar.Proofs.GL.SType,
    NumModule.tyNameOk st.name = true
  | .i32 => by decide
  | .i64 => by decide
  | .f32 => by decide
  | .f64 => by decide

/-! ## The empty body -/

/-- The tail ` {}`, newline: the function's empty braces. -/
theorem seg_emptyTail {src : LexSource} {pre : List Char}
    (hX : src.chars.toList = pre ++ " {}\n".toList ++ []) :
    RunSeg src pre.length (pre.length + 4) 4 [.lbrace, .rbrace] := by
  have s := RunSeg.refl (src := src) (pre.length + 0)
  have s := RunSeg.seq s (Silmaril.Proofs.Wasm.Wax.Full.LexInt.RunSeg.sspaces hX 0 1 (c := '{')
    (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (Silmaril.Proofs.Wasm.Wax.Full.LexInt.RunSeg.sfixed hX 1 1 (s := "{")
    (t := .lbrace) (c0 := '{') (rest := []) (c := '}') (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (Silmaril.Proofs.Wasm.Wax.Full.LexInt.RunSeg.sfixed hX 2 1 (s := "}")
    (t := .rbrace) (c0 := '}') (rest := []) (c := '\n') (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by simp)
  have s := RunSeg.seq s (Silmaril.Proofs.Wasm.Wax.Full.LexInt.RunSeg.snewline hX 3 (by decide)
    (by decide)) (by simp)
  exact s.congr (by simp) (by simp) (by simp) (by simp)

/-- **The `run` module with an empty body**, `… -> w {}`. -/
theorem lex_emptyModule (w : String) (hw : NumModule.tyNameOk w = true) :
    ∃ ts, lex (String.ofList (NumModule.NP1 ++ w.toList ++ NumModule.NP2 ++ w.toList ++
        " {}\n".toList)).toUTF8 = .ok ts ∧
      ts.toList.map (·.tok) = numPrefixKinds w ++ [.rbrace, .eof] := by
  have hwa : ∀ c ∈ w.toList, c.toNat < 128 := by
    unfold tyNameOk at hw
    cases hwl : w.toList with
    | nil => simp
    | cons c0 rest =>
      rw [hwl] at hw
      simp only [Bool.and_eq_true] at hw
      intro c hc
      simpa using List.all_eq_true.mp hw.1.1.1.1.1.2 c hc
  generalize htl : " {}\n".toList = tl
  have htla : tl.all (·.toNat < 128) = true := by rw [← htl]; decide
  have htl4 : tl.length = 4 := by rw [← htl]; decide
  have ha : ascii (String.ofList (NP1 ++ w.toList ++ NP2 ++ w.toList ++ tl)).toList = true := by
    rw [String.toList_ofList]
    refine List.all_eq_true.mpr fun c hc => ?_
    simp only [List.mem_append] at hc
    rcases hc with (((hc | hc) | hc) | hc) | hc
    · simpa using List.all_eq_true.mp (show NP1.all (·.toNat < 128) = true by decide) c hc
    · simpa using hwa c hc
    · simpa using List.all_eq_true.mp (show NP2.all (·.toNat < 128) = true by decide) c hc
    · simpa using hwa c hc
    · simpa using List.all_eq_true.mp htla c hc
  obtain ⟨d, hdec, hX, -⟩ := Proofs.Wasm.Wax.Full.LexInt.StringLit.decode_ascii ha
  rw [String.toList_ofList] at hX
  have hdsize : d.size = (NP1 ++ w.toList ++ NP2 ++ w.toList ++ tl).length := by
    rw [← hX]; simp
  simp only [lex, hdec, bind, Except.bind]
  generalize (⟨d.map (·.1), d.map (·.2),
    (String.ofList (NP1 ++ w.toList ++ NP2 ++ w.toList ++ tl)).toUTF8.size⟩ :
    LexSource) = src at hX ⊢
  obtain ⟨c0, rest, hwl, hc1, hc2⟩ := tyName_head w hw
  have hwlen : w.toList.length = w.length := String.length_toList
  have s1 := seg_NP1 (src := src) (pre := []) (X := w.toList ++ NP2 ++ w.toList ++ tl)
    (x0 := c0) (X' := rest ++ NP2 ++ w.toList ++ tl) (by rw [hX]; simp)
    (by rw [hwl]; simp) hc1 hc2
  have s2 := seg_tyName (src := src) (pre := NP1) w hw (post := NP2.tail ++ w.toList ++ tl)
    (c := ';') (.inl rfl) (by rw [hX]; simp [NP2])
  have s3 := seg_NP2 (src := src) (pre := NP1 ++ w.toList) (X := w.toList ++ tl)
    (x0 := c0) (X' := rest ++ tl) (by rw [hX]; simp) (by rw [hwl]; simp) hc1 hc2
  have s4 := seg_tyName (src := src) (pre := NP1 ++ w.toList ++ NP2) w hw
    (post := tl.tail) (c := ' ') (.inr rfl) (by rw [hX, ← htl]; simp)
  have s5 := seg_emptyTail (src := src) (pre := NP1 ++ w.toList ++ NP2 ++ w.toList)
    (by rw [hX, ← htl]; simp)
  have s := RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 (by simp [NP1]))
    s3 (by simp [NP1, hwlen]; omega)) s4 (by simp [NP1, NP2, hwlen])) s5
    (by simp [NP1, NP2, hwlen]; omega)
  have hsize : 0 + 19 + 4 + 37 + w.length * 2 = src.chars.size := by
    rw [← Array.length_toList, hX]; simp [NP1, NP2, htl4, hwlen]; omega
  obtain ⟨ts, hrun, hts⟩ := RunSeg.finish s (by simp [NP1, NP2, hwlen] at hsize ⊢; omega)
    (d.size + 1 - (12 + 1 + 22 + 1 + 4))
  rw [show d.size + 2 = (d.size + 1 - (12 + 1 + 22 + 1 + 4)) + 1 + (12 + 1 + 22 + 1 + 4) by
    simp [NP1, NP2, htl4] at hdsize; omega]
  refine ⟨ts, hrun, ?_⟩
  rw [hts]
  simp [numPrefixKinds]
  with_unfolding_all decide

theorem emptyModuleText_eq (w : String) :
    emptyModuleText w = String.ofList (NP1 ++ w.toList ++ NP2 ++ w.toList ++ " {}\n".toList) := by
  rw [← String.toList_inj]
  simp [emptyModuleText, String.toList_append, NP1, NP2]

end Silmaril.Proofs.Wasm.Wax.Full.LexInt.CallModule
