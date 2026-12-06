module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.DFn.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamXTreeSource
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBStmtText
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCallModuleParse
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBStmtParse
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamArgListParse
public import Silmaril.Wasm.Wax.Full.LexInt.StmtRun.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs

@[expose] public section

/-! # Proofs: the source prefix on the declared-local subprofile

* **Decompile and AST** (`decompile_d`, `ast_d`): `decompile_xtreesModL` gives the AST, which is
  the two-parameter `run` module over `dStmts f`.
* **Render** (`render_dstmt`, `render_dModule`): writes by `BStmtText.render_gstmt`; the
  declaration and read are new. The module goes through `CallModuleParse.render_boundModule`.
* **Lex** (`stmtLex_d`, `lex_dModule`): writes by `BStmtText.seg_gstmt`. The declaration and read
  (`seg_decl`, `seg_read`) are new, composed from the shared lexer segments. The module goes
  through `LexInt.lex_boundStmtModule`.
* **Parse** (`dstep`, `dseq`, `parseTokens_d`):
  - writes by `BStmtParse.frun_bstmt`;
  - declarations by `statement_let_decl`;
  - the read by `frun_expr_ident` and `statement_ident`;
  - the module by `parseTokens_boundBody`.
* **Source prefix** (`sourcePrefix_d`, `roundTrip_sourcePrefix_d`).

The other lanes' lemmas are used read-only.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DFnP

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.XTreeSourceP (pw_toX)
open Silmaril.Wasm.Wax.Full.LexInt

/-! ## Decompile and the AST -/

theorem ty_toX' (t : IntType) (ps : List Silmaril.Wasm.NumType) (sigs : List NumSig)
    (h0 : ps[0]? = some (.int t)) (h1 : ps[1]? = some (.int t)) :
    ∀ a : OpTree, (a.toX t).ty? ps sigs = some (.int t)
  | .param k => by
    rcases k with ⟨_ | _ | k, hk⟩
    · exact h0
    · exact h1
    · omega
  | .bin o a b => by
    simp [OpTree.toX, XTree.ty?, ty_toX' t ps sigs h0 h1 a, ty_toX' t ps sigs h0 h1 b]

theorem localTy_d (t : IntType) (nl k : Nat) (hk : k < 2 + nl) :
    localTy? [.int t, .int t] (List.replicate nl (.int t)) k = some (.int t) := by
  unfold localTy?
  split
  · rename_i h; rcases k with _ | _ | k <;> simp at h ⊢; omega
  · rename_i h; simp at h; rw [List.getElem?_replicate]; simp; omega

theorem typesOk_d (f : DFn) : xtypesOkL [("run", f.toX)] = true := by
  simp only [xtypesOkL, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, ?_⟩
  · rw [List.all_eq_true]
    intro w hw
    simp only [DFn.toX, List.mem_map] at hw
    obtain ⟨⟨k, a⟩, _, rfl⟩ := hw
    simp only [xsetOk, DFn.toX, localTy_d f.t f.nl k.val k.isLt, beq_iff_eq]
    exact ty_toX' f.t _ _ rfl rfl a
  · show (([.int f.t, .int f.t] : List Silmaril.Wasm.NumType) ++
      List.replicate f.nl (.int f.t))[f.r.val]? = some (.int f.t)
    have hk := f.r.isLt
    rcases hr : f.r.val with _ | _ | k
    · rfl
    · rfl
    · rw [hr] at hk; simp [List.getElem?_replicate]; omega

theorem decompile_d (f : DFn) :
    Convert.decompile (dMod f) = .ok (xtreesAstL [("run", f.toX)]) :=
  decompile_xtreesModL _ (by simp) (by simp)
    (by intro p hp; simp at hp; subst hp; simpa [DFn.toX] using f.bounded) (typesOk_d f)

theorem declsOf_d (t : IntType) (nl : Nat) :
    declsOf 2 (List.replicate nl (.int t)) =
      ((List.range nl).map (fun j => DStmt.decl (2 + j))).map (DStmt.wax t) := by
  simp only [declsOf, List.map_map]
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp [DStmt.wax, List.getElem_zipIdx]

theorem ast_d (f : DFn) :
    xtreesAstL [("run", f.toX)] = boundModuleAst f.t ((dStmts f).map (DStmt.wax f.t)) := by
  have hs : declsOf 2 (List.replicate f.nl (.int f.t)) ++ f.toX.toB.stmts =
      (dStmts f).map (DStmt.wax f.t) := by
    simp only [dStmts, List.map_append, declsOf_d, List.append_assoc]
    congr 1
    simp only [XFnL.toB, DFn.toX, List.flatMap_map, List.map_cons, List.map_nil]
    congr 1
    · induction f.ws with
      | nil => rfl
      | cons w ws ih =>
        simp only [List.map_cons, List.flatMap_cons, ih]
        simp [xsetStmts, pw_toX, DStmt.wax, setWax]
  unfold xtreesAstL
  rw [← hs]
  rfl

/-! ## Render -/

/-- A statement's printed text, without its `;`. -/
def dtext (t : IntType) : DStmt → List Char
  | .decl k => "let ".toList ++ (Convert.localName k).toList ++ ": ".toList ++ (tyName t).toList
  | .set k a => GStmt.text t (.setTree k a)
  | .read k => (Convert.localName k).toList

theorem render_dstmt (n : Nat) (t : IntType) : ∀ s : DStmt,
    Render.expr n Render.pStmt (s.wax t) = .ok (String.ofList (dtext t s))
  | .set k a => by
    have := Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BStmtText.render_gstmt n t (.setTree k a)
    exact this
  | .decl k => by
    cases t <;>
    simp [DStmt.wax, dtext, Render.expr, Render.desc, Convert.mk, Instr.noLoc,
      Instr.ofDesc, Convert.ident, Convert.L, Located.noLoc, Convert.numType, Render.valType,
      bind, Except.bind, pure, Except.pure, tyName] <;>
    (rw [← String.toList_inj]; simp)
  | .read k => by
    simp [DStmt.wax, dtext, Render.expr, Render.desc, Convert.mk, Instr.noLoc,
      Instr.ofDesc, Convert.ident, Convert.L, Located.noLoc, pure, Except.pure, Render.pStmt]

theorem dstmt_startsWithBlock (t : IntType) :
    ∀ s : DStmt, Render.startsWithBlock (s.wax t) = false
  | .set k a => by
    have := Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BStmtText.gstmt_startsWithBlock t
      (.setTree k a)
    exact this
  | .decl _ | .read _ => by
    simp [DStmt.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Render.startsWithBlock]

theorem stmts_dstmts (n : Nat) (t : IntType) : ∀ ss : List DStmt,
    Render.stmts n (ss.map (DStmt.wax t)) =
      .ok (String.ofList (ss.flatMap fun s => (Render.indent n).toList ++ dtext t s ++ [';', '\n']))
  | [] => by simp [Render.stmts, pure, Except.pure]
  | s :: ss => by
    have ih := stmts_dstmts n t ss
    simp only [List.map_cons, Render.stmts, render_dstmt n t s, dstmt_startsWithBlock t s, ih,
      bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq]
    rw [← String.toList_inj]
    simp

/-- The printed body of a non-empty statement list. -/
def dBody (t : IntType) (s : DStmt) (ss : List DStmt) : List Char :=
  dtext t s ++ ss.flatMap (fun e => ";\n    ".toList ++ dtext t e)

theorem dshift (t : IntType) : ∀ ss : List DStmt,
    ";\n".toList ++ ss.flatMap (fun s => "    ".toList ++ dtext t s ++ [';', '\n']) =
      ss.flatMap (fun s => ";\n    ".toList ++ dtext t s) ++ ";\n".toList
  | [] => rfl
  | s :: ss => by
    have ih := dshift t ss
    simp only [List.flatMap_cons] at ih ⊢
    simp only [List.append_assoc] at ih ⊢
    rw [← ih]
    simp

theorem render_dModule (t : IntType) (s : DStmt) (ss : List DStmt) :
    Render.render (boundModuleAst t ((s :: ss).map (DStmt.wax t))) =
      .ok (String.ofList ((modPrefix t).toList ++ dBody t s ss ++ ";\n}\n".toList)) := by
  have hs := stmts_dstmts 1 t (s :: ss)
  have hrest : String.ofList ((s :: ss).flatMap fun s =>
        (Render.indent 1).toList ++ dtext t s ++ [';', '\n']) =
      "    " ++ String.ofList (dtext t s ++ [';', '\n'] ++
        ss.flatMap fun s => (Render.indent 1).toList ++ dtext t s ++ [';', '\n']) := by
    rw [← String.toList_inj]; simp [Render.indent]
  rw [hrest] at hs
  rw [Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CallModuleParse.render_boundModule t _ _ hs]
  congr 1
  rw [← String.toList_inj]
  have h2 := congrArg (· ++ ['}', '\n']) (dshift t ss)
  simp [dBody, Render.indent]
  simp only [List.append_assoc] at h2 ⊢
  simpa using h2

/-! ## Lex -/

open Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree in
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Call in
theorem seg_decl (t : IntType) {src : LexSource} {pre post : List Char} (k : Nat)
    (h : src.chars.toList = pre ++ dtext t (.decl k) ++ ';' :: post) :
    ∃ n, RunSeg src pre.length (pre.length + (dtext t (.decl k)).length) n
      ((DStmt.decl k).kinds t) := by
  have hx := localName_toList' k
  have hw : Silmaril.Proofs.Wasm.Wax.Full.LexInt.NumModule.tyNameOk (tyName t) = true := by
    cases t <;> decide
  obtain ⟨y0, y, hy⟩ : ∃ y0 y, (tyName t).toList = y0 :: y ∧ y0 = 'i' := by
    cases t <;> exact ⟨_, _, rfl, rfl⟩
  have h' : src.chars.toList = pre ++ ['l', 'e', 't'] ++ ' ' ::
      ('x' :: '_' :: (toString k).toList ++ ':' :: ' ' :: ((tyName t).toList ++ ';' :: post)) := by
    rw [h]; simp [dtext, hx]
  have s1 := seg_fixed (s := "let") (t := .let_) (by decide) (by decide) h' (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have s2 := seg_space (pre := pre ++ ['l', 'e', 't']) (d := 'x')
    (post := '_' :: (toString k).toList ++ ':' :: ' ' :: ((tyName t).toList ++ ';' :: post))
    (by rw [h']; simp) (by decide) (by decide)
  have s3 := seg_name_of (pre := pre ++ ['l', 'e', 't', ' ']) k (.inr rfl)
    (c := ':') (post := ' ' :: ((tyName t).toList ++ ';' :: post)) ⟨by decide, by decide⟩
    (by rw [h']; simp)
  have s4 := seg_fixed (pre := pre ++ ['l', 'e', 't', ' '] ++ ('x' :: '_' :: (toString k).toList))
    (s := ":") (t := .colon) (c0 := ':') (rest := []) (c := ' ')
    (post := (tyName t).toList ++ ';' :: post)
    (by decide) (by decide) (by rw [h']; simp) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have s5 := seg_space
    (pre := pre ++ ['l', 'e', 't', ' '] ++ ('x' :: '_' :: (toString k).toList) ++ [':'])
    (d := y0) (post := y ++ ';' :: post)
    (by rw [h', hy.1]; simp) (by rw [hy.2]; decide) (by rw [hy.2]; decide)
  have s6 := Silmaril.Proofs.Wasm.Wax.Full.LexInt.NumModule.seg_tyName (src := src)
    (pre := pre ++ ['l', 'e', 't', ' '] ++ ('x' :: '_' :: (toString k).toList) ++ [':', ' '])
    (tyName t) hw (c := ';') (post := post) (.inl rfl) (by rw [h']; simp)
  refine ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 (by simp)) s3
    (by simp)) s4 (by simp; omega)) s5 (by simp; omega)) s6 (by simp; omega)).congr rfl ?_ rfl ?_⟩
  · simp [dtext, hx, String.length_toList]; omega
  · rw [show String.ofList ('x' :: '_' :: (toString k).toList) = Convert.localName k by
      rw [← hx, String.ofList_toList]]
    simp [DStmt.kinds]

open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Call in
theorem seg_read {src : LexSource} {pre post : List Char} (t : IntType) (k : Nat)
    (h : src.chars.toList = pre ++ dtext t (.read k) ++ ';' :: post) :
    ∃ n, RunSeg src pre.length (pre.length + (dtext t (.read k)).length) n
      ((DStmt.read k).kinds t) := by
  have hx := localName_toList' k
  have h' : src.chars.toList = pre ++ ('x' :: '_' :: (toString k).toList) ++ ';' :: post := by
    rw [h]; simp [dtext, hx]
  have s1 := seg_name (pre := pre) (post := post) k (.inr rfl) (.inr (.inr (.inr (.inr rfl)))) h'
  refine ⟨_, s1.congr rfl ?_ rfl ?_⟩
  · simp [dtext, hx]
  · rw [show String.ofList ('x' :: '_' :: (toString k).toList) = Convert.localName k by
      rw [← hx, String.ofList_toList]]
    simp [DStmt.kinds]

theorem dtext_ascii (t : IntType) : ∀ s : DStmt, ∀ x ∈ dtext t s, x.toNat < 128 := by
  have hk : ∀ k, ∀ x ∈ (Convert.localName k).toList, x.toNat < 128 := fun k =>
    Silmaril.Proofs.Wasm.Wax.Full.LexInt.CallModule.text_ascii (.var k)
  have hy : ∀ x ∈ (tyName t).toList, x.toNat < 128 := by
    cases t <;> exact Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BStmtText.lit_ascii (by decide)
  intro s x hx
  cases s with
  | decl k =>
    simp only [dtext, List.mem_append] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · exact Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BStmtText.lit_ascii (by decide) x hx
    · exact hk k x hx
    · exact Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BStmtText.lit_ascii (by decide) x hx
    · exact hy x hx
  | set k a =>
    exact Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BStmtText.gtext_ascii t (.setTree k a) x hx
  | read k => exact hk k x hx

theorem dtext_head (t : IntType) :
    ∀ s : DStmt, ∃ d r, dtext t s = d :: r ∧ d ≠ ' ' ∧ d ≠ '\t'
  | .decl _ => ⟨'l', _, by simp [dtext]; rfl, by decide, by decide⟩
  | .set k a => Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BStmtText.gtext_head t (.setTree k a)
  | .read k => ⟨'x', _, by
      simp [dtext, Silmaril.Proofs.Wasm.Wax.Full.LexInt.Call.localName_toList' k]; rfl,
      by decide, by decide⟩

theorem seg_dstmt (t : IntType) {src : LexSource} {pre post : List Char} :
    ∀ s : DStmt, src.chars.toList = pre ++ dtext t s ++ ';' :: post →
      ∃ n, RunSeg src pre.length (pre.length + (dtext t s).length) n (s.kinds t)
  | .decl k, h => seg_decl t k h
  | .read k, h => seg_read t k h
  | .set k a, h => by
    obtain ⟨n, hs⟩ := Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BStmtText.seg_gstmt t
      (.setTree k a) h
    refine ⟨n, hs.congr rfl rfl rfl ?_⟩
    simp [Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BStmtText.lexK, DStmt.kinds,
      Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BStmtText.kinds_low a 2 (by omega)]

/-- A statement as a `StmtRun` statement. -/
def dlex (t : IntType) (s : DStmt) : LexStmt := ⟨dtext t s, s.kinds t⟩

theorem stmtLex_d (t : IntType) (s : DStmt) : StmtLex (dlex t s) :=
  ⟨dtext_head t s, dtext_ascii t s, fun _ _ _ h => seg_dstmt t s h⟩

/-- The body's token kinds: each statement's kinds and `;`. -/
def dbodyKinds (t : IntType) (ss : List DStmt) : List Token :=
  ss.flatMap fun s => s.kinds t ++ [.semi]

theorem lex_dModule (t : IntType) (s : DStmt) (ss : List DStmt) :
    ∃ ts, lex (String.ofList ((modPrefix t).toList ++ dBody t s ss ++ ";\n}\n".toList)).toUTF8 =
        .ok ts ∧ ts.toList.map (·.tok) = boundModKinds t (dbodyKinds t (s :: ss)) := by
  obtain ⟨ts, hl, hk⟩ := lex_boundStmtModule t (dlex t s) (ss.map (dlex t))
    (stmtLex_d t s) (by simpa using fun e _ => stmtLex_d t e)
  refine ⟨ts, ?_, ?_⟩
  · simpa [dBody, stmtsLit, dlex, List.flatMap_map] using hl
  · rw [hk]
    have hshift : ∀ es : List DStmt,
        es.flatMap (fun a => Token.semi :: a.kinds t) ++ [Token.semi] =
          Token.semi :: es.flatMap (fun a => a.kinds t ++ [Token.semi]) := by
      intro es
      induction es with
      | nil => rfl
      | cons e es ih => simp only [List.flatMap_cons, List.cons_append, List.append_assoc, ih]; rfl
    simp only [stmtsKinds, dlex, List.flatMap_map, dbodyKinds, List.flatMap_cons,
      List.append_assoc, hshift]
    rfl

/-! ## Parse -/

open Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse

/-- The statement fuel each statement's cursor needs. -/
def dfuel : DStmt → Nat
  | .decl _ => 2
  | .set _ a => 16 * a.size + 17
  | .read _ => 4

/-- The body's statement fuel. -/
def dbodyFuel (ss : List DStmt) : Nat := ss.foldr (fun s m => max (dfuel s) m) 0

theorem dstep {ts : Array LToken} {t : IntType} {n i : Nat} :
    ∀ (s : DStmt) (rest : List Token), (KL ts).drop i = s.kinds t ++ .semi :: rest →
      dfuel s ≤ n →
      ∃ tok r e q, (KL ts).drop i = tok :: r ∧ StmtHead tok ∧ i < q ∧
        frun (statement ts n) i = .ok (e, q) ∧ (KL ts).drop q = .semi :: rest ∧
        q = i + (s.kinds t).length ∧ relocInstr Loc.dummy e = s.wax t
  | .set k a, rest, h, hn => by
    have h' : (KL ts).drop i = (BStmt.setTree (Convert.localName k) a).kinds t ++ rest := by
      simpa [BStmt.kinds, DStmt.kinds] using h
    obtain ⟨tok, r, e, q, hd, hh, hiq, hst, hq, hql, hw⟩ :=
      Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BStmtParse.frun_bstmt _ rest h'
        (by simpa [BStmt.fuel, dfuel] using hn)
    exact ⟨tok, r, e, q, hd, hh, hiq, hst, hq,
      by simp [BStmt.kinds, DStmt.kinds] at hql ⊢; omega,
      by rw [hw]; rfl⟩
  | .decl k, rest, h, hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp [dfuel] at hn; omega⟩
    have h' : (KL ts).drop i = .let_ :: .ident (Convert.localName k) :: .colon ::
        .ident (Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse.sty t).name ::
          .semi :: rest := by
      rw [Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse.sty_name]
      simpa [DStmt.kinds] using h
    obtain ⟨l, l', hst⟩ := statement_let_decl (n := m) h' (by simp)
    have hq : (KL ts).drop (i + 4) = .semi :: rest := by
      have := fdrop_add (l := [.let_, .ident (Convert.localName k), .colon,
        .ident (Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse.sty t).name])
        (r := .semi :: rest) (by rw [h']; rfl)
      simpa using this
    exact ⟨_, _, _, _, h', stmtHead_let, by omega, hst, hq, by simp [DStmt.kinds],
      by simp only [DStmt.wax]; cases t <;> rfl⟩
  | .read k, rest, h, hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by simp [dfuel] at hn; omega⟩
    have h' : (KL ts).drop i = .ident (Convert.localName k) :: .semi :: rest := by
      simpa [DStmt.kinds] using h
    obtain ⟨lx, hx⟩ :=
      Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ArgListParse.frun_expr_ident
      (m := m) (mp := 0) h' ⟨by simp, by simp, by simp⟩ (Or.inl (by simp))
    have hst := statement_ident (n := m + 2) h' (by simp) rfl hx (Or.inl rfl)
    exact ⟨_, _, _, _, h', stmtHead_ident _, by omega, hst, fdrop_succ h',
      by simp [DStmt.kinds], rfl⟩

theorem dseq {ts : Array LToken} {t : IntType} :
    ∀ (ss : List DStmt) (i n : Nat) (r : List Token),
      (KL ts).drop i = dbodyKinds t ss ++ .rbrace :: r → dbodyFuel ss ≤ n →
      ∃ es, StmtSeq ts n i es (i + (dbodyKinds t ss).length) ∧
        es.map (relocInstr Loc.dummy) = ss.map (DStmt.wax t)
  | [], i, _, _, _, _ => ⟨[], by simp [dbodyKinds, StmtSeq], rfl⟩
  | s :: ss, i, n, r, h, hn => by
    have hn' : dfuel s ≤ n ∧ dbodyFuel ss ≤ n := by
      simp only [dbodyFuel, List.foldr_cons] at hn ⊢; omega
    have h1 : (KL ts).drop i = s.kinds t ++ .semi :: (dbodyKinds t ss ++ .rbrace :: r) := by
      simpa [dbodyKinds] using h
    obtain ⟨tok, r0, e, q, hd, hh, hiq, hst, hq, hql, hw⟩ := dstep s _ h1 hn'.1
    obtain ⟨es, hs, hes⟩ := dseq ss (q + 1) n r (fdrop_succ hq) hn'.2
    refine ⟨e :: es, ?_, by simp [hw, hes]⟩
    have : i + (dbodyKinds t (s :: ss)).length = q + 1 + (dbodyKinds t ss).length := by
      simp [dbodyKinds, hql]; omega
    rw [this]
    exact stmtSeq_cons hd hh hiq hst hq hs

theorem dfuel_le (t : IntType) : ∀ s : DStmt,
    dfuel s ≤ 16 * (s.kinds t ++ [Token.semi]).length + 18
  | .decl _ => by simp [dfuel]
  | .read _ => by simp [dfuel]
  | .set _ a => by
    have := Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse.size_le_kinds 0 a
    simp [dfuel, DStmt.kinds]; omega

theorem dbodyFuel_le (t : IntType) :
    ∀ ss : List DStmt, dbodyFuel ss ≤ 16 * (dbodyKinds t ss).length + 18
  | [] => by simp [dbodyFuel]
  | s :: ss => by
    have h1 := dfuel_le t s
    have h2 := dbodyFuel_le t ss
    simp only [dbodyFuel, List.foldr_cons] at h2 ⊢
    simp only [dbodyKinds, List.flatMap_cons, List.length_append] at h1 h2 ⊢
    omega

theorem parseTokens_d {ts : Array LToken} {t : IntType} (ss : List DStmt)
    (h : ts.toList.map (·.tok) = boundModKinds t (dbodyKinds t ss)) :
    ∃ p, parseTokens ts = .ok p ∧
      relocModule Loc.dummy p = boundModuleAst t (ss.map (DStmt.wax t)) := by
  have hb := dbodyFuel_le t ss
  have hlen := congrArg List.length h
  simp only [List.length_map, Array.length_toList, boundModKinds, boundPrefixKinds,
    List.length_append, List.length_cons, List.length_nil] at hlen
  refine parseTokens_boundBody (d := dbodyFuel ss) (fun n hn => ?_) (by omega) h
  have h34 : (KL ts).drop 34 = dbodyKinds t ss ++ .rbrace :: [.eof] := by
    have h' : KL ts = boundPrefixKinds t ++ (dbodyKinds t ss ++ [.rbrace, .eof]) := by
      simpa [KL, boundModKinds] using h
    rw [h']
    simp [boundPrefixKinds]
  exact dseq ss 34 n _ h34 hn

/-! ## The source prefix -/

theorem dStmts_cons (f : DFn) : ∃ s ss, dStmts f = s :: ss := by
  unfold dStmts
  cases h : (List.range f.nl).map (fun j => DStmt.decl (2 + j)) ++
      f.ws.map (fun w => DStmt.set w.1.val w.2) with
  | nil => exact ⟨_, _, rfl⟩
  | cons s ss => exact ⟨s, ss ++ [.read f.r.val], by simp⟩

theorem sourcePrefix_d (f : DFn) :
    ∃ str p, Convert.decompile (dMod f) = .ok (xtreesAstL [("run", f.toX)]) ∧
      Render.render (xtreesAstL [("run", f.toX)]) = .ok str ∧
      parseString str = .ok p ∧ SameUpToLoc p (xtreesAstL [("run", f.toX)]) := by
  obtain ⟨s, ss, hs⟩ := dStmts_cons f
  obtain ⟨ts, hl, hk⟩ := lex_dModule f.t s ss
  obtain ⟨p, hp, hrel⟩ := parseTokens_d (t := f.t) (s :: ss) hk
  refine ⟨String.ofList ((modPrefix f.t).toList ++ dBody f.t s ss ++ ";\n}\n".toList), p,
    decompile_d f, ?_, by simp only [parseString, parseBytes, hl, hp], ?_⟩
  · rw [ast_d, hs]; exact render_dModule f.t s ss
  · rw [ast_d, hs]
    unfold SameUpToLoc
    rw [← relocModule_relocModule ⟨0, 0⟩ Loc.dummy p, hrel]

theorem roundTrip_sourcePrefix_d (f : DFn) :
    ∃ p, RoundTrip.sourcePrefix (dMod f) = .ok p ∧
      SameUpToLoc p (xtreesAstL [("run", f.toX)]) := by
  obtain ⟨str, p, hd, hr, hp, hsame⟩ := sourcePrefix_d f
  refine ⟨p, ?_, hsame⟩
  simp only [RoundTrip.sourcePrefix, hd, hr, hp, Except.mapError, bind, Except.bind]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DFnP
