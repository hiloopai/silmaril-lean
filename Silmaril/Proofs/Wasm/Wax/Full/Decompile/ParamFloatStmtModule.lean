module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatStmtModule.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32ModuleParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BodyModuleParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatLeafText.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Reify.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.StmtRun.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFloatLeafParse
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFloatLeafText
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCallModuleParse
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.NumModule
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamStmtListParse

@[expose] public section

/-! # Proofs: render, lex and parse the `run` module with float-leaf statements

* Parse: `expr_fleaf_semi`, `fstmt_step` and `fstmts_seq`. Any list of `FStmt`s before `}` is a
  `StmtSeq` at every statement fuel from `10`.
* Lex: `stmtLex_f`, built from `FloatLeafText.seg_fleaf`.
* Render: `stmts_fstmts`, built from `FloatLeafText.render_fleaf`.
* `parseString_render_fstmts`: the closed composition.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FloatStmtModule

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse
open Silmaril.Wasm.Wax.Full.LexInt

/-! ## Parse -/

theorem fleafKinds_low (t : Silmaril.Wasm.FloatType) (p : Nat) (hp : p ≤ 12)
    (b : BitVec t.width) : fleafKinds t p b = fleafKinds t 0 b := by
  cases t
  · rfl
  · have h1 : fleafParen .f64 p b = false := by
      simp [fleafParen]; omega
    have h2 : fleafParen .f64 0 b = false := by simp [fleafParen]
    simp only [fleafKinds, h1, h2]

/-- A float leaf at level 0 before `;`, as a whole `expr`. -/
theorem expr_fleaf_semi : ∀ (t : Silmaril.Wasm.FloatType) (b : BitVec t.width)
    {ts : Array LToken} {n i : Nat} {r : List Token},
    (KL ts).drop i = fleafKinds t 0 b ++ .semi :: r →
    ∃ e, frun (expr ts (n + 8) 0 false) i = .ok ((e, .plain), i + (fleafKinds t 0 b).length) ∧
      relocInstr Loc.dummy e = floatWax t b
  | .f32, b, ts, n, i, r, h => by
    obtain ⟨e, he, hr⟩ := exprF32Lit b ts n i r h
    exact ⟨e, he, hr.trans (floatLit_eq_floatWax .f32 b)⟩
  | .f64, b, ts, n, i, r, h => by
    have hk : fleafKinds .f64 0 b =
        floatSignedKinds (floatNeg 11 52 b.toNat) (floatMag 11 52 b.toNat) := by
      simp [fleafKinds, fleafParen]
    rw [hk] at h ⊢
    obtain ⟨e, he, hr⟩ := expr_float_signed (n := n + 4) h (Or.inl (by simp))
    exact ⟨e, he, hr.trans
      (Proofs.Wasm.Wax.Full.Decompile.Param.FloatLeafParse.floatWax_f64 b).symm⟩

/-- The first token of a float leaf: a plain literal head that starts an expression. -/
theorem fleaf_head (t : Silmaril.Wasm.FloatType) (b : BitVec t.width) :
    ∃ u rest, fleafKinds t 0 b = u :: rest ∧ LitHead u ∧ startsExpr u = true := by
  cases t
  · exact ⟨.lparen, _, rfl, Or.inr (Or.inl rfl), rfl⟩
  · have hk : fleafKinds .f64 0 b =
        floatSignedKinds (floatNeg 11 52 b.toNat) (floatMag 11 52 b.toNat) := by
      simp [fleafKinds, fleafParen]
    rw [hk]
    cases floatNeg 11 52 b.toNat
    · by_cases hm : floatMag 11 52 b.toNat = "inf"
      · exact ⟨.inf, [], by simp [floatSignedKinds, floatMagTok, hm],
          Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      · exact ⟨.float (floatMag 11 52 b.toNat), [], by simp [floatSignedKinds, floatMagTok, hm],
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩)))), rfl⟩
    · exact ⟨.minus, _, rfl, Or.inl rfl, rfl⟩

/-- One float-leaf statement, at any statement fuel from `10`. -/
theorem fstmt_step {ts : Array LToken} {n i : Nat} {rest : List Token} (hn : 10 ≤ n) :
    ∀ s : FStmt, (KL ts).drop i = s.kinds ++ .semi :: rest →
      ∃ tok r e q, (KL ts).drop i = tok :: r ∧ StmtHead tok ∧ i < q ∧
        frun (statement ts n) i = .ok (e, q) ∧ (KL ts).drop q = .semi :: rest ∧
        q = i + s.kinds.length ∧ relocInstr Loc.dummy e = s.wax
  | .ret t b, h => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 + 1 := ⟨n - 10, by omega⟩
    rw [FStmt.kinds, fleafKinds_low t 2 (by omega)] at h
    obtain ⟨u, rest', hu, -, hse⟩ := fleaf_head t b
    have h1 := fdrop_succ h
    obtain ⟨e, he, hr⟩ := expr_fleaf_semi t b (n := m + 1) h1
    have h' : (KL ts).drop i = .return_ :: u :: (rest' ++ .semi :: rest) := by
      rw [h, hu]; rfl
    obtain ⟨l, hst⟩ := statement_return (n := m + 9) h' hse he
    refine ⟨_, _, _, _, h', stmtHead_return, by omega, hst, fdrop_add h1, ?_, ?_⟩
    · simp [FStmt.kinds, fleafKinds_low t 2 (by omega)]; omega
    · simp only [FStmt.wax]; rw [← hr]; rfl
  | .leaf t b, h => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 + 2 := ⟨n - 10, by omega⟩
    rw [FStmt.kinds, fleafKinds_low t 1 (by omega)] at h
    obtain ⟨u, rest', hu, hlh, -⟩ := fleaf_head t b
    obtain ⟨e, he, hr⟩ := expr_fleaf_semi t b (n := m) h
    have h' : (KL ts).drop i = u :: (rest' ++ .semi :: rest) := by rw [h, hu]; rfl
    have hst := statement_lit (n := m + 8) h' hlh he (Or.inl rfl)
    refine ⟨_, _, _, _, h', Proofs.Wasm.Wax.Full.Decompile.Param.StmtListParse.stmtHead_lit hlh, ?_, hst, fdrop_add h, ?_, ?_⟩
    · rw [hu]; simp
    · simp [FStmt.kinds, fleafKinds_low t 1 (by omega)]
    · exact hr

/-- The body tokens of a statement list: each statement's kinds and its `;`. -/
def fBody (ss : List FStmt) : List Token := ss.flatMap fun s => s.kinds ++ [.semi]

/-- **Any list of float-leaf statements** before `}` is a `StmtSeq` at every statement fuel from
`10`. -/
theorem fstmts_seq {ts : Array LToken} {n : Nat} (hn : 10 ≤ n) :
    ∀ (ss : List FStmt) (i : Nat) (r : List Token),
      (KL ts).drop i = fBody ss ++ .rbrace :: r →
      ∃ es, StmtSeq ts n i es (i + (fBody ss).length) ∧
        es.map (relocInstr Loc.dummy) = ss.map FStmt.wax
  | [], i, _, _ => ⟨[], by simp [fBody, StmtSeq], rfl⟩
  | s :: ss, i, r, h => by
    have h0 : (KL ts).drop i = s.kinds ++ .semi :: (fBody ss ++ .rbrace :: r) := by
      rw [h]; simp [fBody]
    obtain ⟨tok, r0, e, q, hd, hh, hiq, hst, hq, hql, hw⟩ := fstmt_step hn s h0
    obtain ⟨es, hs, hes⟩ := fstmts_seq hn ss (q + 1) r (fdrop_succ hq)
    refine ⟨e :: es, ?_, by simp [hw, hes]⟩
    have : i + (fBody (s :: ss)).length = q + 1 + (fBody ss).length := by
      rw [hql]; simp [fBody]; omega
    rw [this]
    exact stmtSeq_cons hd hh hiq hst hq hs

/-- **Token level**: the `run` module with any float-leaf body parses back. -/
theorem parseTokens_fstmts {ts : Array LToken} {st : SType} (ss : List FStmt)
    (h : ts.toList.map (·.tok) = stmtModKinds st.name (fBody ss)) :
    ∃ p, parseTokens ts = .ok p ∧
      relocModule Loc.dummy p = bodyModuleAst st.full (ss.map FStmt.wax) := by
  refine parseTokens_stmtBody (d := 10) (fun n hn => ?_) (by omega) h
  have h24 : (KL ts).drop 24 = fBody ss ++ .rbrace :: [.eof] := by
    have h' : KL ts = numPrefixKinds st.name ++ (fBody ss ++ [.rbrace, .eof]) := by
      simpa [KL, stmtModKinds] using h
    rw [h']
    simp [numPrefixKinds]
  exact fstmts_seq hn ss 24 _ h24

/-! ## Lex -/

theorem fleafText_head (t : Silmaril.Wasm.FloatType) (p : Nat) (b : BitVec t.width) :
    ∃ d r, fleafText t p b = d :: r ∧ d ≠ ' ' ∧ d ≠ '\t' := by
  cases t
  · exact ⟨'(', _, rfl, by decide, by decide⟩
  · cases hp : fleafParen .f64 p b
    · have hmag : floatMag 11 52 b.toNat =
          Decompile.Convert.floatMagnitude 11 52 (b.toNat % 2 ^ (11 + 52)) := rfl
      obtain ⟨d, r, hd, hdv⟩ := Proofs.Wasm.Wax.Full.LexInt.NumModule.signedMag_head
        (floatNeg 11 52 b.toNat) 11 52 (b.toNat % 2 ^ (11 + 52))
      refine ⟨d, r, ?_, by rcases hdv with rfl | rfl | rfl | rfl <;> decide,
        by rcases hdv with rfl | rfl | rfl | rfl <;> decide⟩
      simp only [fleafText, hp, Bool.false_eq_true, ↓reduceIte, hmag]
      exact hd
    · exact ⟨'(', '-' :: ((floatMag 11 52 b.toNat).toList ++ [')']), by simp [fleafText, hp],
        by decide, by decide⟩

theorem lit_ascii {l : List Char} (h : l.all (fun c => decide (c.toNat < 128)) = true) :
    ∀ x ∈ l, x.toNat < 128 := fun x hx => by simpa using List.all_eq_true.mp h x hx

theorem fleafText_ascii (t : Silmaril.Wasm.FloatType) (p : Nat) (b : BitVec t.width) :
    ∀ c ∈ fleafText t p b, c.toNat < 128 := by
  have hm : ∀ e m bits, ∀ c ∈ (floatMag e m bits).toList, c.toNat < 128 := fun e m bits =>
    Proofs.Wasm.Wax.Full.LexInt.NumModule.floatMag_ascii e m _
  intro c hc
  cases t
  · simp only [fleafText, List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | ((hc | hc) | hc)
    · decide
    · split at hc <;> simp at hc; subst hc; decide
    · exact hm _ _ _ c hc
    · exact lit_ascii (by decide) c hc
  · simp only [fleafText] at hc
    split at hc
    · simp only [List.mem_cons, List.mem_append] at hc
      rcases hc with rfl | rfl | hc | hc
      · decide
      · decide
      · exact hm _ _ _ c hc
      · simp at hc; subst hc; decide
    · simp only [List.mem_append] at hc
      rcases hc with hc | hc
      · split at hc <;> simp at hc; subst hc; decide
      · exact hm _ _ _ c hc

/-- A float-leaf statement as a `StmtRun` statement. -/
def lexF (s : FStmt) : LexStmt := ⟨s.text, s.kinds⟩

open Silmaril.Proofs.Wasm.Wax.Full.LexInt in
/-- Every float-leaf statement provides the `StmtRun` lexer facts. -/
theorem stmtLex_f : ∀ s : FStmt, StmtLex (lexF s)
  | .leaf t b => ⟨fleafText_head t 1 b, fleafText_ascii t 1 b, fun _ _ _ h =>
      FloatLeafText.seg_fleaf t 1 b h (.inr (.inr (.inl rfl)))⟩
  | .ret t b => by
    obtain ⟨d, r, hd, hd1, hd2⟩ := fleafText_head t 2 b
    refine ⟨⟨'r', _, rfl, by decide, by decide⟩, fun c hc => ?_, fun src pre post h => ?_⟩
    · simp only [lexF, FStmt.text, List.mem_append] at hc
      rcases hc with hc | hc
      · exact lit_ascii (by decide) c hc
      · exact fleafText_ascii t 2 b c hc
    · simp only [lexF, FStmt.text] at h ⊢
      have h' : src.chars.toList = pre ++ ['r', 'e', 't', 'u', 'r', 'n'] ++ ' ' ::
          (fleafText t 2 b ++ ';' :: post) := by rw [h]; simp
      have s1 := OpTree.seg_fixed (s := "return") (t := .return_) (by decide) (by decide) h'
        (by decide) (by decide) (by decide) (by decide) (by decide)
      have s2 := OpTree.seg_space (pre := pre ++ ['r', 'e', 't', 'u', 'r', 'n']) (d := d)
        (post := r ++ ';' :: post) (by rw [h', hd]; simp) hd1 hd2
      obtain ⟨n3, s3⟩ := FloatLeafText.seg_fleaf t 2 b
        (pre := pre ++ ['r', 'e', 't', 'u', 'r', 'n', ' ']) (post := post) (c := ';')
        (by rw [h']; simp) (.inr (.inr (.inl rfl)))
      exact ⟨_, (RunSeg.seq (RunSeg.seq s1 s2 (by simp)) s3 (by simp)).congr rfl
        (by simp; omega) rfl (by simp [FStmt.kinds])⟩

theorem fBody_eq (s : FStmt) (ss : List FStmt) :
    fBody (s :: ss) = stmtsKinds (lexF s) (ss.map lexF) ++ [.semi] := by
  induction ss generalizing s with
  | nil => simp [fBody, stmtsKinds, lexF]
  | cons s' ss ih =>
    have := ih s'
    simp only [fBody, List.flatMap_cons, stmtsKinds, List.map_cons, lexF] at this ⊢
    rw [this]
    simp

/-! ## Render -/

theorem render_fstmt (n : Nat) : ∀ s : FStmt,
    Render.expr n Render.pStmt s.wax = .ok (String.ofList s.text)
  | .leaf t b => FloatLeafText.render_fleaf n Render.pStmt t b
  | .ret t b => by
    have h : Render.expr n 2 (floatWax t b) = .ok (String.ofList (fleafText t 2 b)) :=
      FloatLeafText.render_fleaf n 2 t b
    simp [FStmt.wax, FStmt.text, Render.expr, Render.desc, Convert.mk, Instr.noLoc, Instr.ofDesc,
      h, bind, Except.bind, pure, Except.pure, Render.paren, Render.pStmt, Render.pAssign]
    rw [← String.toList_inj]; simp

theorem fstmt_startsWithBlock : ∀ s : FStmt, Render.startsWithBlock s.wax = false
  | .ret _ _ => by simp [FStmt.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Render.startsWithBlock]
  | .leaf t b => by
    cases t <;> simp only [FStmt.wax, floatWax, ascribed, signed] <;> split <;>
      simp [Convert.mk, Instr.noLoc, Instr.ofDesc, Render.startsWithBlock, Render.isBlockLike]

theorem stmts_fstmts (n : Nat) : ∀ ss : List FStmt,
    Render.stmts n (ss.map FStmt.wax) =
      .ok (String.ofList (ss.flatMap fun s => (Render.indent n).toList ++ s.text ++ [';', '\n']))
  | [] => by simp [Render.stmts, pure, Except.pure]
  | s :: ss => by
    have ih := stmts_fstmts n ss
    simp only [List.map_cons, Render.stmts, render_fstmt n s, fstmt_startsWithBlock s, ih,
      bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq]
    rw [← String.toList_inj]
    simp

theorem fshift : ∀ ss : List FStmt,
    ";\n".toList ++ ss.flatMap (fun s => "    ".toList ++ s.text ++ [';', '\n']) =
      ss.flatMap (fun s => ";\n    ".toList ++ s.text) ++ ";\n".toList
  | [] => rfl
  | s :: ss => by
    have ih := fshift ss
    simp only [List.flatMap_cons] at ih ⊢
    simp only [List.append_assoc] at ih ⊢
    rw [← ih]
    simp

/-- **Render** the `run` module with a non-empty float-leaf body. -/
theorem render_fModule (st : SType) (s : FStmt) (ss : List FStmt) :
    Render.render (bodyModuleAst st.full ((s :: ss).map FStmt.wax)) =
      .ok (String.ofList ((numPrefix st.name).toList ++ stmtsLit (lexF s) (ss.map lexF) ++
        ";\n}\n".toList)) := by
  rw [Proofs.Wasm.Wax.Full.Decompile.Param.CallModuleParse.render_bodyModule st _ _
    (stmts_fstmts 1 (s :: ss)) (by rw [ne_eq, ← String.toList_inj]; simp [Render.indent])]
  congr 1
  rw [← String.toList_inj]
  have hs := fshift ss
  simp [numPrefix, String.toList_append, stmtsLit, lexF, Render.indent, List.flatMap_map]
  simp only [List.append_assoc] at hs ⊢
  have h2 := congrArg (· ++ ['}', '\n']) hs
  simpa using h2

/-! ## Render, lex and parse -/

/-- **Render, then production `parseString`**, the `run` module with any non-empty float-leaf
body, up to locations. -/
theorem parseString_render_fstmts (st : SType) (s : FStmt) (ss : List FStmt) :
    ∃ str p, Render.render (bodyModuleAst st.full ((s :: ss).map FStmt.wax)) = .ok str ∧
      parseString str = .ok p ∧
      relocModule Loc.dummy p = bodyModuleAst st.full ((s :: ss).map FStmt.wax) := by
  obtain ⟨ts, hl, hk⟩ := lex_stmtModule st (lexF s) (ss.map lexF) (stmtLex_f s)
    (by simpa using fun e _ => stmtLex_f e)
  have hk' : ts.toList.map (·.tok) = stmtModKinds st.name (fBody (s :: ss)) := by
    rw [hk, fBody_eq]; simp [constModKinds, stmtModKinds]
  obtain ⟨p, hp, hrel⟩ := parseTokens_fstmts (s :: ss) hk'
  exact ⟨_, p, render_fModule st s ss, by simp only [parseString, parseBytes, hl, hp], hrel⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FloatStmtModule
