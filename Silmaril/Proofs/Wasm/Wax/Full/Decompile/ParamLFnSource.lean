module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LFnSource.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LFn.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LTreeParse.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.LTree.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLTreeParse
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.LTree
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDFn
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeModuleParse
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBStmtText
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBStmtParse
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCallModuleParse
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamArgListParse
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTreeModule
public import Silmaril.Wasm.Wax.Full.LexInt.StmtRun.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
-- Scoped to this proof module: the parser's range loops unfold only with the bodies of
-- `Init.Data.Range.Basic` visible (as in #8446).
import all Init.Data.Range.Basic

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LFnSourceP

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExprLoop
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LTreeParse
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse (stmtSafe)

variable {N : Nat}

/-! ## Parse helpers for trees over any local -/

theorem kinds_stmtL : ∀ (p : Nat) (b : LTree N), (b.kinds p).all stmtSafe = true
  | _, .local _ => rfl
  | p, .bin o a b => by
    have ha := kinds_stmtL 13 a
    have ha' := kinds_stmtL (binLvl o) a
    have hb := kinds_stmtL 2 b
    have hb' := kinds_stmtL (binLvl o + 1) b
    have ht : stmtSafe (binTok o) = true := by
      cases o <;> (try rename_i s; cases s) <;> rfl
    simp only [LTree.kinds]
    have hid : ∀ x, stmtSafe (.ident x) = true := fun _ => rfl
    split <;> split <;> simp [List.all_append, ha, ha', hb, hb', ht, hid] <;> decide

theorem frun_plainStatement_ltree {ts : Array LToken} {i n : Nat} {e : LTree N} {r : List Token}
    (h : (KL ts).drop i = e.kinds 0 ++ .semi :: r) :
    ∃ x, frun (plainStatement ts (n + 16 * e.size + 16 + 1)) i =
      .ok (x, i + (e.kinds 0).length) ∧ relocInstr Loc.dummy x = e.wax := by
  obtain ⟨x, k, he, hw, hk⟩ := frun_expr_tree e.size e (le_refl _) n 0 .semi r i h
    (Or.inl (by simp))
  refine ⟨x, ?_, hw⟩
  rcases hk with rfl | rfl <;> simp only [plainStatement, frun_bind, he] <;> rfl

theorem frun_statement_ltree {ts : Array LToken} {i n : Nat} {e : LTree N} {r : List Token}
    (h : (KL ts).drop i = e.kinds 0 ++ .semi :: r) :
    ∃ x, frun (statement ts (n + 16 * e.size + 16 + 1 + 1)) i =
      .ok (x, i + (e.kinds 0).length) ∧ relocInstr Loc.dummy x = e.wax := by
  obtain ⟨x, hp, hw⟩ := frun_plainStatement_ltree (n := n) h
  refine ⟨x, ?_, hw⟩
  obtain ⟨t0, r0, h0⟩ : ∃ t0 r0, e.kinds 0 = t0 :: r0 := by
    rcases kinds_head 0 e with hh | ⟨_, hh⟩ <;>
    · cases hk : e.kinds 0 with
      | nil => simp [hk] at hh
      | cons t r => exact ⟨t, r, rfl⟩
  obtain ⟨t1, r1, h1⟩ : ∃ t1 r1, r0 ++ .semi :: r = t1 :: r1 := by
    cases r0 with
    | nil => exact ⟨_, _, rfl⟩
    | cons t r => exact ⟨_, _, rfl⟩
  have hd1 : (KL ts).drop i = t0 :: t1 :: r1 := by rw [h, h0, List.cons_append, h1]
  have hsafe : stmtSafe t1 = true := by
    cases r0 with
    | nil => simp at h1; rw [← h1.1]; rfl
    | cons t rr =>
      simp at h1
      have := kinds_stmtL 0 e
      rw [h0, List.all_cons, Bool.and_eq_true, List.all_eq_true] at this
      exact this.2 t1 (by simp [h1.1])
  obtain ⟨s0, hs0⟩ := frun_startPos ts i
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) hd1 rfl
  have hp' : frun (plainStatement ts (n + 16 * e.size + 17)) i = _ := hp
  simp only [statement, frun_bind, hs0, hpk, htok, frun_peek2 hd1]
  rcases kinds_head 0 e with hh | ⟨kk, hh⟩ <;>
    simp only [h0, List.head?_cons, Option.some.injEq] at hh <;> subst hh
  · exact hp'
  · cases t1 <;> first | (exfalso; simp [stmtSafe, compoundOp?] at hsafe; done) | exact hp'

theorem size_le_kindsL : ∀ (p : Nat) (e : LTree N), e.size ≤ (e.kinds p).length
  | _, .local _ => by simp [LTree.size, LTree.kinds]
  | p, .bin o a b => by
    have ha := size_le_kindsL 13 a
    have ha' := size_le_kindsL (binLvl o) a
    have hb := size_le_kindsL 2 b
    have hb' := size_le_kindsL (binLvl o + 1) b
    simp only [LTree.kinds, LTree.size]
    split <;> split <;> simp <;> omega

theorem kinds_lowL : ∀ (e : LTree N) (p : Nat), p ≤ 2 → e.kinds p = e.kinds 0
  | .local _, _, _ => rfl
  | .bin o a b, p, hp => by
    have h1 : ¬ binLvl o < p := by cases o <;> simp [binLvl] <;> omega
    have h2 : ¬ binLvl o < 0 := by omega
    simp [LTree.kinds, h1, h2]

theorem tree_headL (e : LTree N) : ∃ u rest, e.kinds 0 = u :: rest ∧
    (u = .lparen ∨ ∃ k, u = .ident (Convert.localName k)) := by
  rcases kinds_head 0 e with h | ⟨k, h⟩ <;>
  · cases hk : e.kinds 0 with
    | nil => simp [hk] at h
    | cons u rest =>
      simp only [hk, List.head?_cons, Option.some.injEq] at h
      exact ⟨u, rest, rfl, by subst h; first | exact Or.inl rfl | exact Or.inr ⟨k, rfl⟩⟩

theorem ltext_ascii : ∀ (p : Nat) (e : LTree N),
    (ltext p e).all (fun c => decide (c.toNat < 128)) = true
  | _, .local k => by
    have := Silmaril.Proofs.Wasm.Wax.Full.LexInt.CallModule.text_ascii (.var k.val)
    simp only [ltext, List.all_eq_true, decide_eq_true_eq]
    simpa [GenCall.text] using this
  | p, .bin o a b => by
    have hrot : (rotName o).toList.all (fun c => decide (c.toNat < 128)) = true := by
      obtain ⟨x, hx, hxv⟩ := Proofs.Wasm.Wax.Full.LexInt.OpTree.rotName_toList (o := o)
      rw [hx]; rcases hxv with rfl | rfl <;> decide
    have hs : (binSpell o).toList.all (fun c => decide (c.toNat < 128)) = true := by
      cases o <;> (try (rename_i s; cases s)) <;> decide
    simp only [ltext]
    split <;> split <;>
      simp [List.all_append, List.all_cons, ltext_ascii, hrot, hs]

/-! ## Render -/

theorem ltree_isBlockLike : ∀ e : LTree N, Render.isBlockLike e.wax = false
  | .local _ => by simp [LTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Render.isBlockLike]
  | .bin o a b => by
    cases o <;> (try rename_i s; cases s) <;>
      simp [LTree.wax, binBody, Convert.mk, Instr.noLoc, Instr.ofDesc, Convert.intBinOp,
        Convert.method, Render.isBlockLike]

theorem ltree_startsWithBlock : ∀ e : LTree N, Render.startsWithBlock e.wax = false
  | .local _ => by
    simp [LTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Render.startsWithBlock]
  | .bin o a b => by
    have ha := ltree_startsWithBlock a
    have hb := ltree_isBlockLike a
    cases o <;> (try rename_i s; cases s) <;>
      simp_all [LTree.wax, binBody, Convert.mk, Instr.noLoc, Instr.ofDesc, Convert.intBinOp,
        Convert.method, Render.startsWithBlock, Render.isBlockLike]

theorem render_lstmt (n : Nat) (t : IntType) : ∀ s : LStmt N,
    Render.expr n Render.pStmt (s.wax t) = .ok (String.ofList (s.text t))
  | .value e => by
    simp only [LStmt.wax, LStmt.text]
    exact Silmaril.Proofs.Wasm.Wax.Full.LexInt.LTree.render_ltree n e Render.pStmt
  | .set k a => by
    have he : Render.expr n 2 a.wax = .ok (String.ofList (ltext 2 a)) :=
      Silmaril.Proofs.Wasm.Wax.Full.LexInt.LTree.render_ltree n a Render.pAssign
    simp [LStmt.wax, LStmt.text, Render.expr, Render.desc, Convert.mk, Instr.noLoc,
      Instr.ofDesc, Convert.ident, Convert.L, Located.noLoc, he, bind, Except.bind, pure,
      Except.pure, Render.paren, Render.pStmt, Render.pAssign]
    rw [← String.toList_inj]; simp
  | .decl k => by
    cases t <;>
    simp [LStmt.wax, LStmt.text, Render.expr, Render.desc, Convert.mk, Instr.noLoc,
      Instr.ofDesc, Convert.ident, Convert.L, Located.noLoc, Convert.numType, Render.valType,
      bind, Except.bind, pure, Except.pure, tyName] <;>
    (rw [← String.toList_inj]; simp)

theorem lstmt_startsWithBlock (t : IntType) :
    ∀ s : LStmt N, Render.startsWithBlock (s.wax t) = false
  | .value e => ltree_startsWithBlock e
  | .decl _ | .set _ _ => by
    simp [LStmt.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Render.startsWithBlock]

theorem stmts_lstmts (n : Nat) (t : IntType) : ∀ ss : List (LStmt N),
    Render.stmts n (ss.map (LStmt.wax t)) =
      .ok (String.ofList (ss.flatMap fun s => (Render.indent n).toList ++ s.text t ++ [';', '\n']))
  | [] => by simp [Render.stmts, pure, Except.pure]
  | s :: ss => by
    have ih := stmts_lstmts n t ss
    simp only [List.map_cons, Render.stmts, render_lstmt n t s, lstmt_startsWithBlock t s, ih,
      bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq]
    rw [← String.toList_inj]
    simp

/-- The printed body of a non-empty statement list. -/
def lBody (t : IntType) (s : LStmt N) (ss : List (LStmt N)) : List Char :=
  s.text t ++ ss.flatMap (fun e => ";\n    ".toList ++ e.text t)

theorem lshift (t : IntType) : ∀ ss : List (LStmt N),
    ";\n".toList ++ ss.flatMap (fun s => "    ".toList ++ s.text t ++ [';', '\n']) =
      ss.flatMap (fun s => ";\n    ".toList ++ s.text t) ++ ";\n".toList
  | [] => rfl
  | s :: ss => by
    have ih := lshift t ss
    simp only [List.flatMap_cons] at ih ⊢
    simp only [List.append_assoc] at ih ⊢
    rw [← ih]
    simp

theorem render_lModule (t : IntType) (s : LStmt N) (ss : List (LStmt N)) :
    Render.render (boundModuleAst t ((s :: ss).map (LStmt.wax t))) =
      .ok (String.ofList ((modPrefix t).toList ++ lBody t s ss ++ ";\n}\n".toList)) := by
  have hs := stmts_lstmts 1 t (s :: ss)
  have hrest : String.ofList ((s :: ss).flatMap fun s =>
        (Render.indent 1).toList ++ s.text t ++ [';', '\n']) =
      "    " ++ String.ofList (s.text t ++ [';', '\n'] ++
        ss.flatMap fun s => (Render.indent 1).toList ++ s.text t ++ [';', '\n']) := by
    rw [← String.toList_inj]; simp [Render.indent]
  rw [hrest] at hs
  rw [Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CallModuleParse.render_boundModule t _ _ hs]
  congr 1
  rw [← String.toList_inj]
  have h2 := congrArg (· ++ ['}', '\n']) (lshift t ss)
  simp [lBody, Render.indent]
  simp only [List.append_assoc] at h2 ⊢
  simpa using h2

/-! ## Lex -/

theorem text_decl (t : IntType) (k : Nat) :
    (LStmt.decl k : LStmt N).text t =
      Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DFnP.dtext t (.decl k) := rfl

theorem kinds_decl (t : IntType) (k : Nat) :
    (LStmt.decl k : LStmt N).kinds t = (DStmt.decl k).kinds t := rfl

open Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree in
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Call in
theorem seg_set (t : IntType) {src : LexSource} {pre post : List Char} (k : Nat) (e : LTree N)
    (h : src.chars.toList = pre ++ (LStmt.set k e : LStmt N).text t ++ ';' :: post) :
    ∃ n, RunSeg src pre.length (pre.length + ((LStmt.set k e : LStmt N).text t).length) n
      ([.ident (Convert.localName k), .equal] ++ e.kinds 2) := by
  have hx := localName_toList' k
  obtain ⟨d, r, hd, hd'⟩ := Silmaril.Proofs.Wasm.Wax.Full.LexInt.LTree.ltext_head e 2
  have h' : src.chars.toList = pre ++ ('x' :: '_' :: (toString k).toList) ++ ' ' ::
      ('=' :: ' ' :: (ltext 2 e ++ ';' :: post)) := by
    rw [h]; simp [LStmt.text, hx]
  have s1 := seg_name (pre := pre) k (.inr rfl) (.inr (.inl rfl)) h'
  have s2 := seg_space (pre := pre ++ ('x' :: '_' :: (toString k).toList)) (d := '=')
    (post := ' ' :: (ltext 2 e ++ ';' :: post)) (by rw [h']; simp) (by decide) (by decide)
  have s3 := seg_fixed (pre := pre ++ ('x' :: '_' :: (toString k).toList) ++ [' '])
    (s := "=") (t := .equal) (c0 := '=') (rest := []) (c := ' ')
    (post := ltext 2 e ++ ';' :: post) (by decide) (by decide) (by rw [h']; simp)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have s4 := seg_space (pre := pre ++ ('x' :: '_' :: (toString k).toList) ++ [' ', '='])
    (d := d) (post := r ++ ';' :: post) (by rw [h', hd]; simp)
    (by rcases hd' with rfl | rfl <;> decide) (by rcases hd' with rfl | rfl <;> decide)
  obtain ⟨n5, s5⟩ := Silmaril.Proofs.Wasm.Wax.Full.LexInt.LTree.seg_ltree e 2
    (pre := pre ++ ('x' :: '_' :: (toString k).toList) ++ [' ', '=', ' '])
    (post := post) (c := ';') (by rw [h']; simp) (.inr (.inr (.inr rfl)))
  refine ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 (by simp)) s3 (by simp; omega))
    s4 (by simp; omega)) s5 (by simp; omega)).congr rfl ?_ rfl ?_⟩
  · simp [LStmt.text, hx]; omega
  · rw [show String.ofList ('x' :: '_' :: (toString k).toList) = Convert.localName k by
      rw [← hx, String.ofList_toList]]
    simp

theorem ltextS_ascii (t : IntType) : ∀ s : LStmt N, ∀ x ∈ s.text t, x.toNat < 128 := by
  have hk : ∀ k, ∀ x ∈ (Convert.localName k).toList, x.toNat < 128 := fun k =>
    Silmaril.Proofs.Wasm.Wax.Full.LexInt.CallModule.text_ascii (.var k)
  have he : ∀ p (e : LTree N), ∀ x ∈ ltext p e, x.toNat < 128 := fun p e x hx => by
    simpa using List.all_eq_true.mp (ltext_ascii p e) x hx
  intro s x hx
  cases s with
  | decl k => exact Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DFnP.dtext_ascii t (.decl k) x hx
  | set k e =>
    simp only [LStmt.text, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact hk k x hx
    · exact Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BStmtText.lit_ascii (by decide) x hx
    · exact he 2 e x hx
  | value e => exact he 1 e x hx

theorem ltextS_head (t : IntType) :
    ∀ s : LStmt N, ∃ d r, s.text t = d :: r ∧ d ≠ ' ' ∧ d ≠ '\t'
  | .decl _ => ⟨'l', _, by simp [LStmt.text]; rfl, by decide, by decide⟩
  | .set k _ => ⟨'x', _, by
      simp [LStmt.text, Silmaril.Proofs.Wasm.Wax.Full.LexInt.Call.localName_toList' k]; rfl,
      by decide, by decide⟩
  | .value e => by
    obtain ⟨d, r, hd, hd'⟩ := Silmaril.Proofs.Wasm.Wax.Full.LexInt.LTree.ltext_head e 1
    exact ⟨d, r, by simp [LStmt.text, hd], by rcases hd' with rfl | rfl <;> decide,
      by rcases hd' with rfl | rfl <;> decide⟩

theorem seg_lstmt (t : IntType) {src : LexSource} {pre post : List Char} :
    ∀ s : LStmt N, src.chars.toList = pre ++ s.text t ++ ';' :: post →
      ∃ n, RunSeg src pre.length (pre.length + (s.text t).length) n (s.kinds t)
  | .decl k, h => Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DFnP.seg_decl t k h
  | .set k e, h => by
    obtain ⟨n, hs⟩ := seg_set t k e h
    exact ⟨n, hs.congr rfl rfl rfl (by simp [LStmt.kinds, kinds_lowL e 2 (by omega)])⟩
  | .value e, h => by
    obtain ⟨n, hs⟩ := Silmaril.Proofs.Wasm.Wax.Full.LexInt.LTree.seg_ltree e 1 h
      (.inr (.inr (.inr rfl)))
    exact ⟨n, hs.congr rfl rfl rfl (by simp [LStmt.kinds, kinds_lowL e 1 (by omega)])⟩

/-- A statement as a `StmtRun` statement. -/
def llex (t : IntType) (s : LStmt N) : LexStmt := ⟨s.text t, s.kinds t⟩

theorem stmtLex_l (t : IntType) (s : LStmt N) : StmtLex (llex t s) :=
  ⟨ltextS_head t s, ltextS_ascii t s, fun _ _ _ h => seg_lstmt t s h⟩

/-- The body's token kinds: each statement's kinds and `;`. -/
def lbodyKinds (t : IntType) (ss : List (LStmt N)) : List Token :=
  ss.flatMap fun s => s.kinds t ++ [.semi]

theorem lex_lModule (t : IntType) (s : LStmt N) (ss : List (LStmt N)) :
    ∃ ts, lex (String.ofList ((modPrefix t).toList ++ lBody t s ss ++ ";\n}\n".toList)).toUTF8 =
        .ok ts ∧ ts.toList.map (·.tok) = boundModKinds t (lbodyKinds t (s :: ss)) := by
  obtain ⟨ts, hl, hk⟩ := lex_boundStmtModule t (llex t s) (ss.map (llex t))
    (stmtLex_l t s) (by simpa using fun e _ => stmtLex_l t e)
  refine ⟨ts, ?_, ?_⟩
  · simpa [lBody, stmtsLit, llex, List.flatMap_map] using hl
  · rw [hk]
    have hshift : ∀ es : List (LStmt N),
        es.flatMap (fun a => Token.semi :: a.kinds t) ++ [Token.semi] =
          Token.semi :: es.flatMap (fun a => a.kinds t ++ [Token.semi]) := by
      intro es
      induction es with
      | nil => rfl
      | cons e es ih => simp only [List.flatMap_cons, List.cons_append, List.append_assoc, ih]; rfl
    simp only [stmtsKinds, llex, List.flatMap_map, lbodyKinds, List.flatMap_cons,
      List.append_assoc, hshift]
    rfl

/-! ## Parse -/

open Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse

/-- The statement fuel each statement's cursor needs. -/
def lfuel : LStmt N → Nat
  | .decl _ => 2
  | .set _ a => 16 * a.size + 17
  | .value e => 16 * e.size + 18

/-- The body's statement fuel. -/
def lbodyFuel (ss : List (LStmt N)) : Nat := ss.foldr (fun s m => max (lfuel s) m) 0

theorem lstep {ts : Array LToken} {t : IntType} {n i : Nat} :
    ∀ (s : LStmt N) (rest : List Token), (KL ts).drop i = s.kinds t ++ .semi :: rest →
      lfuel s ≤ n →
      ∃ tok r e q, (KL ts).drop i = tok :: r ∧ StmtHead tok ∧ i < q ∧
        frun (statement ts n) i = .ok (e, q) ∧ (KL ts).drop q = .semi :: rest ∧
        q = i + (s.kinds t).length ∧ relocInstr Loc.dummy e = s.wax t
  | .set k a, rest, h, hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 16 * a.size + 17 :=
      ⟨n - (16 * a.size + 17), by simp [lfuel] at hn; omega⟩
    have h' : (KL ts).drop i = .ident (Convert.localName k) :: .equal ::
        (a.kinds 0 ++ .semi :: rest) := by
      simpa [LStmt.kinds] using h
    have h2 : (KL ts).drop (i + 2) = a.kinds 0 ++ .semi :: rest := fdrop_succ (fdrop_succ h')
    obtain ⟨y, k', he, hw, _⟩ := frun_expr_tree a.size a (le_refl _) m 0 .semi _ (i + 2) h2
      (Or.inl (by simp))
    obtain ⟨l, l', hst⟩ := statement_set (n := m + 16 * a.size + 16) h' he
    exact ⟨_, _, _, _, h', stmtHead_ident _, by omega, hst, fdrop_add h2,
      by simp [LStmt.kinds]; omega, by simp only [LStmt.wax]; rw [← hw]; rfl⟩
  | .decl k, rest, h, hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp [lfuel] at hn; omega⟩
    have h' : (KL ts).drop i = .let_ :: .ident (Convert.localName k) :: .colon ::
        .ident (Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse.sty t).name ::
          .semi :: rest := by
      rw [Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse.sty_name]
      simpa [LStmt.kinds] using h
    obtain ⟨l, l', hst⟩ := statement_let_decl (n := m) h' (by simp)
    have hq : (KL ts).drop (i + 4) = .semi :: rest := by
      have := fdrop_add (l := [.let_, .ident (Convert.localName k), .colon,
        .ident (Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse.sty t).name])
        (r := .semi :: rest) (by rw [h']; rfl)
      simpa using this
    exact ⟨_, _, _, _, h', stmtHead_let, by omega, hst, hq, by simp [LStmt.kinds],
      by simp only [LStmt.wax]; cases t <;> rfl⟩
  | .value e, rest, h, hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 16 * e.size + 18 :=
      ⟨n - (16 * e.size + 18), by simp [lfuel] at hn; omega⟩
    have h' : (KL ts).drop i = e.kinds 0 ++ .semi :: rest := by simpa [LStmt.kinds] using h
    obtain ⟨y, hst, hw⟩ := frun_statement_ltree (n := m) h'
    obtain ⟨u, rest', hk, hu⟩ := tree_headL e
    have hd : (KL ts).drop i = u :: (rest' ++ .semi :: rest) := by rw [h', hk]; rfl
    have hlen : 0 < (e.kinds 0).length := by rw [hk]; simp
    refine ⟨u, _, y, _, hd, ?_, by omega, hst, fdrop_add h', by simp [LStmt.kinds], hw⟩
    rcases hu with rfl | ⟨k, rfl⟩
    · exact ⟨by simp, by simp, rfl, rfl⟩
    · exact stmtHead_ident _

theorem lseq {ts : Array LToken} {t : IntType} :
    ∀ (ss : List (LStmt N)) (i n : Nat) (r : List Token),
      (KL ts).drop i = lbodyKinds t ss ++ .rbrace :: r → lbodyFuel ss ≤ n →
      ∃ es, StmtSeq ts n i es (i + (lbodyKinds t ss).length) ∧
        es.map (relocInstr Loc.dummy) = ss.map (LStmt.wax t)
  | [], i, _, _, _, _ => ⟨[], by simp [lbodyKinds, StmtSeq], rfl⟩
  | s :: ss, i, n, r, h, hn => by
    have hn' : lfuel s ≤ n ∧ lbodyFuel ss ≤ n := by
      simp only [lbodyFuel, List.foldr_cons] at hn ⊢; omega
    have h1 : (KL ts).drop i = s.kinds t ++ .semi :: (lbodyKinds t ss ++ .rbrace :: r) := by
      simpa [lbodyKinds] using h
    obtain ⟨tok, r0, e, q, hd, hh, hiq, hst, hq, hql, hw⟩ := lstep s _ h1 hn'.1
    obtain ⟨es, hs, hes⟩ := lseq ss (q + 1) n r (fdrop_succ hq) hn'.2
    refine ⟨e :: es, ?_, by simp [hw, hes]⟩
    have : i + (lbodyKinds t (s :: ss)).length = q + 1 + (lbodyKinds t ss).length := by
      simp [lbodyKinds, hql]; omega
    rw [this]
    exact stmtSeq_cons hd hh hiq hst hq hs

theorem lfuel_le (t : IntType) : ∀ s : LStmt N,
    lfuel s ≤ 16 * (s.kinds t ++ [Token.semi]).length + 18
  | .decl _ => by simp [lfuel]
  | .set _ a => by
    have := size_le_kindsL 0 a
    simp [lfuel, LStmt.kinds]; omega
  | .value e => by
    have := size_le_kindsL 0 e
    simp [lfuel, LStmt.kinds]; omega

theorem lbodyFuel_le (t : IntType) :
    ∀ ss : List (LStmt N), lbodyFuel ss ≤ 16 * (lbodyKinds t ss).length + 18
  | [] => by simp [lbodyFuel]
  | s :: ss => by
    have h1 := lfuel_le t s
    have h2 := lbodyFuel_le t ss
    simp only [lbodyFuel, List.foldr_cons] at h2 ⊢
    simp only [lbodyKinds, List.flatMap_cons, List.length_append] at h1 h2 ⊢
    omega

theorem parseTokens_l {ts : Array LToken} {t : IntType} (ss : List (LStmt N))
    (h : ts.toList.map (·.tok) = boundModKinds t (lbodyKinds t ss)) :
    ∃ p, parseTokens ts = .ok p ∧
      relocModule Loc.dummy p = boundModuleAst t (ss.map (LStmt.wax t)) := by
  have hb := lbodyFuel_le t ss
  have hlen := congrArg List.length h
  simp only [List.length_map, Array.length_toList, boundModKinds, boundPrefixKinds,
    List.length_append, List.length_cons, List.length_nil] at hlen
  refine parseTokens_boundBody (d := lbodyFuel ss) (fun n hn => ?_) (by omega) h
  have h34 : (KL ts).drop 34 = lbodyKinds t ss ++ .rbrace :: [.eof] := by
    have h' : KL ts = boundPrefixKinds t ++ (lbodyKinds t ss ++ [.rbrace, .eof]) := by
      simpa [KL, boundModKinds] using h
    rw [h']
    simp [boundPrefixKinds]
  exact lseq ss 34 n _ h34 hn

/-! ## The source prefix -/

theorem lStmts_cons (f : LFn) : ∃ s ss, lStmts f = s :: ss := by
  unfold lStmts
  cases h : (List.range f.nl).map (fun j => (LStmt.decl (2 + j) : LStmt (2 + f.nl))) ++
      f.ws.map (fun w => LStmt.set w.1.val w.2) with
  | nil => exact ⟨_, _, rfl⟩
  | cons s ss => exact ⟨s, ss ++ [.value f.e], by simp⟩

theorem sourcePrefix_l (f : LFn) :
    ∃ str p, Convert.decompile (lMod f) = .ok (xtreesAstL [("run", f.toX)]) ∧
      Render.render (xtreesAstL [("run", f.toX)]) = .ok str ∧
      parseString str = .ok p ∧ SameUpToLoc p (xtreesAstL [("run", f.toX)]) := by
  obtain ⟨s, ss, hs⟩ := lStmts_cons f
  obtain ⟨ts, hl, hk⟩ := lex_lModule f.t s ss
  obtain ⟨p, hp, hrel⟩ := parseTokens_l (t := f.t) (s :: ss) hk
  refine ⟨String.ofList ((modPrefix f.t).toList ++ lBody f.t s ss ++ ";\n}\n".toList), p,
    decompile_l f, ?_, by simp only [parseString, parseBytes, hl, hp], ?_⟩
  · rw [ast_l, hs]; exact render_lModule f.t s ss
  · rw [ast_l, hs]
    unfold SameUpToLoc
    rw [← relocModule_relocModule ⟨0, 0⟩ Loc.dummy p, hrel]

theorem roundTrip_sourcePrefix_l (f : LFn) :
    ∃ p, RoundTrip.sourcePrefix (lMod f) = .ok p ∧
      SameUpToLoc p (xtreesAstL [("run", f.toX)]) := by
  obtain ⟨str, p, hd, hr, hp, hsame⟩ := sourcePrefix_l f
  refine ⟨p, ?_, hsame⟩
  simp only [RoundTrip.sourcePrefix, hd, hr, hp, Except.mapError, bind, Except.bind]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LFnSourceP
