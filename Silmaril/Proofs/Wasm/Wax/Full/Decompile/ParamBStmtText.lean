module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BStmtText.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BStmtParse.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCallModuleParse
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.BoundCallModule
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.Call

@[expose] public section

/-! # Proofs: render, lex and parse generated supported bodies

* Render: `render_gstmt`, `stmts_gstmts` and `render_gModule`. Production `Render.render`
  prints `boundModuleAst t ((s :: ss).map (BStmt.wax t ∘ GStmt.toB))` as `gModText t s ss`.
* Lex: `seg_gstmt`, `seg_grest`, `seg_gbody` and `lex_gModule`. Production `lex` reads
  `gModText t s ss` as exactly `boundModKinds t (bodyKinds t ((s :: ss).map GStmt.toB))`.
* Parse: `parseString_render_gstmts` composes these with `BStmtParse.parseTokens_bstmts`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BStmtText

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CallModuleParse

/-! ## Render -/

theorem opTree_isBlockLike : ∀ e : OpTree, Render.isBlockLike e.wax = false
  | .param _ => by simp [OpTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Render.isBlockLike]
  | .bin o a b => by
    cases o <;> (try rename_i s; cases s) <;>
      simp [OpTree.wax, binBody, Convert.mk, Instr.noLoc, Instr.ofDesc, Convert.intBinOp,
        Convert.method, Render.isBlockLike]

theorem opTree_startsWithBlock : ∀ e : OpTree, Render.startsWithBlock e.wax = false
  | .param _ => by simp [OpTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Render.startsWithBlock]
  | .bin o a b => by
    have ha := opTree_startsWithBlock a
    have hb := opTree_isBlockLike a
    cases o <;> (try rename_i s; cases s) <;>
      simp_all [OpTree.wax, binBody, Convert.mk, Instr.noLoc, Instr.ofDesc, Convert.intBinOp,
        Convert.method, Render.startsWithBlock, Render.isBlockLike]

theorem render_gstmt (n : Nat) (t : Silmaril.Wasm.IntType) : ∀ s : GStmt,
    Render.expr n Render.pStmt ((s.toB).wax t) = .ok (String.ofList (s.text t))
  | .call c => by
    simp only [GStmt.toB, BStmt.wax, callWax_genSpec, GStmt.text]
    exact render_gen n (flatCall c) Render.pStmt (by decide)
  | .tree e => by
    simp only [GStmt.toB, BStmt.wax, GStmt.text]
    exact Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree.render_opTree n e Render.pStmt
  | .letTree k e => by
    have he := Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree.render_opTree n e Render.pAssign
    cases t <;>
    simp [GStmt.toB, BStmt.wax, GStmt.text, Render.expr, Render.desc, Convert.mk, Instr.noLoc,
      Instr.ofDesc, Convert.ident, Convert.L, Located.noLoc, Convert.numType, Render.valType, he,
      bind, Except.bind, pure, Except.pure, tyName] <;>
    (rw [← String.toList_inj]; simp [Render.pAssign])
  | .setTree k e => by
    have he : Render.expr n 2 e.wax = .ok (String.ofList (opText 2 e)) :=
      Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree.render_opTree n e Render.pAssign
    simp [GStmt.toB, BStmt.wax, GStmt.text, Render.expr, Render.desc, Convert.mk, Instr.noLoc,
      Instr.ofDesc, Convert.ident, Convert.L, Located.noLoc, he, bind, Except.bind, pure,
      Except.pure, Render.paren, Render.pStmt, Render.pAssign]
    rw [← String.toList_inj]; simp
  | .retTree e => by
    have he := Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree.render_opTree n e Render.pAssign
    simp [GStmt.toB, BStmt.wax, GStmt.text, Render.expr, Render.desc, Convert.mk, Instr.noLoc,
      Instr.ofDesc, he, bind, Except.bind, pure, Except.pure, Render.paren, Render.pStmt]
    rw [← String.toList_inj]; simp [Render.pAssign]
  | .retName k => by
    simp [GStmt.toB, BStmt.wax, GStmt.text, Render.expr, Render.desc, Convert.mk, Instr.noLoc,
      Instr.ofDesc, Convert.ident, Convert.L, Located.noLoc, bind, Except.bind, pure,
      Except.pure, Render.paren, Render.pStmt]
    rw [← String.toList_inj]; simp

theorem gstmt_startsWithBlock (t : Silmaril.Wasm.IntType) : ∀ s : GStmt,
    Render.startsWithBlock ((s.toB).wax t) = false
  | .call c => by
    simp [GStmt.toB, BStmt.wax, callWax_genSpec, flatCall, GenCall.wax, Convert.mk, Instr.noLoc,
      Instr.ofDesc, Render.startsWithBlock, Render.isBlockLike]
  | .tree e => opTree_startsWithBlock e
  | .letTree _ _ | .setTree _ _ | .retTree _ | .retName _ => by
    simp [GStmt.toB, BStmt.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Render.startsWithBlock]

theorem stmts_gstmts (n : Nat) (t : Silmaril.Wasm.IntType) : ∀ ss : List GStmt,
    Render.stmts n (ss.map fun s => (s.toB).wax t) =
      .ok (String.ofList (ss.flatMap fun s => (Render.indent n).toList ++ s.text t ++ [';', '\n']))
  | [] => by simp [Render.stmts, pure, Except.pure]
  | s :: ss => by
    have ih := stmts_gstmts n t ss
    simp only [List.map_cons, Render.stmts, render_gstmt n t s, gstmt_startsWithBlock t s, ih,
      bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq]
    rw [← String.toList_inj]
    simp

theorem gshift (t : Silmaril.Wasm.IntType) : ∀ ss : List GStmt,
    ";\n".toList ++ ss.flatMap (fun s => "    ".toList ++ s.text t ++ [';', '\n']) =
      ss.flatMap (fun s => ";\n    ".toList ++ s.text t) ++ ";\n".toList
  | [] => rfl
  | s :: ss => by
    have ih := gshift t ss
    simp only [List.flatMap_cons] at ih ⊢
    simp only [List.append_assoc] at ih ⊢
    rw [← ih]
    simp

/-- **Render** the two-parameter module with a non-empty generated body. -/
theorem render_gModule (t : Silmaril.Wasm.IntType) (s : GStmt) (ss : List GStmt) :
    Render.render (boundModuleAst t ((s :: ss).map fun s => (s.toB).wax t)) =
      .ok (gModText t s ss) := by
  have hs := stmts_gstmts 1 t (s :: ss)
  have hrest : String.ofList ((s :: ss).flatMap fun s =>
        (Render.indent 1).toList ++ s.text t ++ [';', '\n']) =
      "    " ++ String.ofList (s.text t ++ [';', '\n'] ++
        ss.flatMap fun s => (Render.indent 1).toList ++ s.text t ++ [';', '\n']) := by
    rw [← String.toList_inj]; simp [Render.indent]
  rw [hrest] at hs
  rw [render_boundModule t _ _ hs]
  congr 1
  rw [← String.toList_inj]
  have h2 := congrArg (· ++ ['}', '\n']) (gshift t ss)
  simp [gModText, gBody, Render.indent]
  simp only [List.append_assoc] at h2 ⊢
  simpa using h2

/-! ## Lex -/

theorem kinds_low : ∀ (e : OpTree) (p : Nat), p ≤ 2 → e.kinds p = e.kinds 0
  | .param _, _, _ => rfl
  | .bin o a b, p, hp => by
    have h1 : ¬ binLvl o < p := by cases o <;> simp [binLvl] <;> omega
    have h2 : ¬ binLvl o < 0 := by omega
    simp [OpTree.kinds, h1, h2]

/-- The lexer's token kinds of a statement's text, without the `;`. -/
def lexK (t : Silmaril.Wasm.IntType) : GStmt → List Token
  | .call c => (flatCall c).kinds
  | .letTree k e => [.let_, .ident (Convert.localName k), .colon, .ident (tyName t), .equal] ++
      e.kinds 2
  | .setTree k e => [.ident (Convert.localName k), .equal] ++ e.kinds 2
  | .retTree e => .return_ :: e.kinds 2
  | .retName k => [.return_, .ident (Convert.localName k)]
  | .tree e => e.kinds 1

theorem toB_kinds (t : Silmaril.Wasm.IntType) : ∀ s : GStmt,
    (s.toB).kinds t = lexK t s ++ [.semi]
  | .call c => by
    simp [GStmt.toB, BStmt.kinds, lexK, callStmtKinds, kinds_genSpec]
  | .letTree k e => by simp [GStmt.toB, BStmt.kinds, lexK, kinds_low e 2 (by omega)]
  | .setTree k e => by simp [GStmt.toB, BStmt.kinds, lexK, kinds_low e 2 (by omega)]
  | .retTree e => by simp [GStmt.toB, BStmt.kinds, lexK, kinds_low e 2 (by omega)]
  | .retName k => by simp [GStmt.toB, BStmt.kinds, lexK]
  | .tree e => by simp [GStmt.toB, BStmt.kinds, lexK, kinds_low e 1 (by omega)]

open Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree in
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Call in
/-- **Lex one statement**, followed by `;`. -/
theorem seg_gstmt (t : Silmaril.Wasm.IntType) {src : LexSource} {pre post : List Char} :
    ∀ s : GStmt, src.chars.toList = pre ++ s.text t ++ ';' :: post →
      ∃ n, RunSeg src pre.length (pre.length + (s.text t).length) n (lexK t s)
  | .call c, h => Silmaril.Wasm.Wax.Full.LexInt.seg_gen (flatCall c) h (.inr (.inr (.inr rfl)))
  | .tree e, h => Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree.seg_opTree e 1 h (.inr (.inr (.inr rfl)))
  | .retName k, h => by
    have hx := localName_toList' k
    have h' : src.chars.toList = pre ++ ['r', 'e', 't', 'u', 'r', 'n'] ++ ' ' ::
        ('x' :: '_' :: (toString k).toList ++ ';' :: post) := by
      rw [h]; simp [GStmt.text, hx]
    have s1 := seg_fixed (s := "return") (t := .return_) (by decide) (by decide) h' (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have s2 := seg_space (pre := pre ++ ['r', 'e', 't', 'u', 'r', 'n']) (d := 'x')
      (post := '_' :: (toString k).toList ++ ';' :: post) (by rw [h']; simp) (by decide)
      (by decide)
    have s3 := seg_name (pre := pre ++ ['r', 'e', 't', 'u', 'r', 'n', ' ']) (post := post) k
      (.inr rfl) (.inr (.inr (.inr (.inr rfl)))) (by rw [h']; simp)
    refine ⟨_, (RunSeg.seq (RunSeg.seq s1 s2 (by simp)) s3 (by simp)).congr rfl ?_ rfl ?_⟩
    · simp [GStmt.text, hx]; omega
    · rw [show String.ofList ('x' :: '_' :: (toString k).toList) = Convert.localName k by
        rw [← hx, String.ofList_toList]]
      simp [lexK]
  | .retTree e, h => by
    obtain ⟨d, r, hd, hd'⟩ := opText_head e 2
    have h' : src.chars.toList = pre ++ ['r', 'e', 't', 'u', 'r', 'n'] ++ ' ' ::
        (opText 2 e ++ ';' :: post) := by
      rw [h]; simp [GStmt.text]
    have s1 := seg_fixed (s := "return") (t := .return_) (by decide) (by decide) h' (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have s2 := seg_space (pre := pre ++ ['r', 'e', 't', 'u', 'r', 'n']) (d := d)
      (post := r ++ ';' :: post) (by rw [h', hd]; simp)
      (by rcases hd' with rfl | rfl <;> decide) (by rcases hd' with rfl | rfl <;> decide)
    obtain ⟨n3, s3⟩ := Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree.seg_opTree e 2 (pre := pre ++ ['r', 'e', 't', 'u', 'r', 'n', ' '])
      (post := post) (c := ';') (by rw [h']; simp) (.inr (.inr (.inr rfl)))
    refine ⟨_, (RunSeg.seq (RunSeg.seq s1 s2 (by simp)) s3 (by simp)).congr rfl ?_ rfl ?_⟩
    · simp [GStmt.text]; omega
    · simp [lexK]
  | .setTree k e, h => by
    have hx := localName_toList' k
    obtain ⟨d, r, hd, hd'⟩ := opText_head e 2
    have h' : src.chars.toList = pre ++ ('x' :: '_' :: (toString k).toList) ++ ' ' ::
        ('=' :: ' ' :: (opText 2 e ++ ';' :: post)) := by
      rw [h]; simp [GStmt.text, hx]
    have s1 := seg_name (pre := pre) k (.inr rfl) (.inr (.inl rfl)) h'
    have s2 := seg_space (pre := pre ++ ('x' :: '_' :: (toString k).toList)) (d := '=')
      (post := ' ' :: (opText 2 e ++ ';' :: post)) (by rw [h']; simp) (by decide) (by decide)
    have s3 := seg_fixed (pre := pre ++ ('x' :: '_' :: (toString k).toList) ++ [' '])
      (s := "=") (t := .equal) (c0 := '=') (rest := []) (c := ' ')
      (post := opText 2 e ++ ';' :: post) (by decide) (by decide) (by rw [h']; simp)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have s4 := seg_space (pre := pre ++ ('x' :: '_' :: (toString k).toList) ++ [' ', '='])
      (d := d) (post := r ++ ';' :: post) (by rw [h', hd]; simp)
      (by rcases hd' with rfl | rfl <;> decide) (by rcases hd' with rfl | rfl <;> decide)
    obtain ⟨n5, s5⟩ := Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree.seg_opTree e 2
      (pre := pre ++ ('x' :: '_' :: (toString k).toList) ++ [' ', '=', ' '])
      (post := post) (c := ';') (by rw [h']; simp) (.inr (.inr (.inr rfl)))
    refine ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 (by simp)) s3 (by simp; omega))
      s4 (by simp; omega)) s5 (by simp; omega)).congr rfl ?_ rfl ?_⟩
    · simp [GStmt.text, hx]; omega
    · rw [show String.ofList ('x' :: '_' :: (toString k).toList) = Convert.localName k by
        rw [← hx, String.ofList_toList]]
      simp [lexK]
  | .letTree k e, h => by
    have hx := localName_toList' k
    obtain ⟨d, r, hd, hd'⟩ := opText_head e 2
    have hw : Silmaril.Proofs.Wasm.Wax.Full.LexInt.NumModule.tyNameOk (tyName t) = true := by cases t <;> decide
    obtain ⟨y0, y, hy⟩ : ∃ y0 y, (tyName t).toList = y0 :: y ∧ y0 = 'i' := by
      cases t <;> exact ⟨_, _, rfl, rfl⟩
    have h' : src.chars.toList = pre ++ ['l', 'e', 't'] ++ ' ' ::
        ('x' :: '_' :: (toString k).toList ++ ':' :: ' ' :: ((tyName t).toList ++ ' ' ::
          ('=' :: ' ' :: (opText 2 e ++ ';' :: post)))) := by
      rw [h]; simp [GStmt.text, hx]
    have s1 := seg_fixed (s := "let") (t := .let_) (by decide) (by decide) h' (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have s2 := seg_space (pre := pre ++ ['l', 'e', 't']) (d := 'x')
      (post := '_' :: (toString k).toList ++ ':' :: ' ' :: ((tyName t).toList ++ ' ' ::
          ('=' :: ' ' :: (opText 2 e ++ ';' :: post)))) (by rw [h']; simp) (by decide) (by decide)
    have s3 := seg_name_of (pre := pre ++ ['l', 'e', 't', ' ']) k (.inr rfl)
      (c := ':') (post := ' ' :: ((tyName t).toList ++ ' ' ::
        ('=' :: ' ' :: (opText 2 e ++ ';' :: post)))) ⟨by decide, by decide⟩ (by rw [h']; simp)
    have s4 := seg_fixed (pre := pre ++ ['l', 'e', 't', ' '] ++ ('x' :: '_' :: (toString k).toList))
      (s := ":") (t := .colon) (c0 := ':') (rest := []) (c := ' ')
      (post := (tyName t).toList ++ ' ' :: ('=' :: ' ' :: (opText 2 e ++ ';' :: post)))
      (by decide) (by decide) (by rw [h']; simp) (by decide) (by decide) (by decide) (by decide)
      (by decide)
    have s5 := seg_space
      (pre := pre ++ ['l', 'e', 't', ' '] ++ ('x' :: '_' :: (toString k).toList) ++ [':'])
      (d := y0) (post := y ++ ' ' :: ('=' :: ' ' :: (opText 2 e ++ ';' :: post)))
      (by rw [h', hy.1]; simp) (by rw [hy.2]; decide) (by rw [hy.2]; decide)
    have s6 := Silmaril.Proofs.Wasm.Wax.Full.LexInt.NumModule.seg_tyName (src := src)
      (pre := pre ++ ['l', 'e', 't', ' '] ++ ('x' :: '_' :: (toString k).toList) ++ [':', ' '])
      (tyName t) hw (c := ' ') (post := '=' :: ' ' :: (opText 2 e ++ ';' :: post)) (.inr rfl)
      (by rw [h']; simp)
    have s7 := seg_space
      (pre := pre ++ ['l', 'e', 't', ' '] ++ ('x' :: '_' :: (toString k).toList) ++ [':', ' '] ++
        (tyName t).toList) (d := '=') (post := ' ' :: (opText 2 e ++ ';' :: post))
      (by rw [h']; simp) (by decide) (by decide)
    have s8 := seg_fixed
      (pre := pre ++ ['l', 'e', 't', ' '] ++ ('x' :: '_' :: (toString k).toList) ++ [':', ' '] ++
        (tyName t).toList ++ [' '])
      (s := "=") (t := .equal) (c0 := '=') (rest := []) (c := ' ')
      (post := opText 2 e ++ ';' :: post) (by decide) (by decide) (by rw [h']; simp)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have s9 := seg_space
      (pre := pre ++ ['l', 'e', 't', ' '] ++ ('x' :: '_' :: (toString k).toList) ++ [':', ' '] ++
        (tyName t).toList ++ [' ', '=']) (d := d) (post := r ++ ';' :: post)
      (by rw [h', hd]; simp) (by rcases hd' with rfl | rfl <;> decide)
      (by rcases hd' with rfl | rfl <;> decide)
    obtain ⟨n10, s10⟩ := Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree.seg_opTree e 2
      (pre := pre ++ ['l', 'e', 't', ' '] ++ ('x' :: '_' :: (toString k).toList) ++ [':', ' '] ++
        (tyName t).toList ++ [' ', '=', ' ']) (post := post) (c := ';') (by rw [h']; simp)
      (.inr (.inr (.inr rfl)))
    refine ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq
      (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 (by simp)) s3 (by simp)) s4 (by simp; omega)) s5
      (by simp; omega)) s6 (by simp; omega)) s7 (by simp [String.length_toList]; omega)) s8 (by simp; omega)) s9 (by simp; omega))
      s10 (by simp; omega)).congr rfl ?_ rfl ?_⟩
    · simp [GStmt.text, hx, String.length_toList]; omega
    · rw [show String.ofList ('x' :: '_' :: (toString k).toList) = Convert.localName k by
        rw [← hx, String.ofList_toList]]
      simp [lexK]

theorem gtext_head (t : Silmaril.Wasm.IntType) : ∀ s : GStmt,
    ∃ d r, s.text t = d :: r ∧ d ≠ ' ' ∧ d ≠ '\t'
  | .call c => by
    obtain ⟨r, hr⟩ := Silmaril.Proofs.Wasm.Wax.Full.LexInt.CallModule.flatCall_head c
    exact ⟨'f', r, by simp [GStmt.text, hr], by decide, by decide⟩
  | .letTree _ _ => ⟨'l', _, by simp [GStmt.text]; rfl, by decide, by decide⟩
  | .setTree k _ => ⟨'x', _, by
      simp [GStmt.text, Silmaril.Proofs.Wasm.Wax.Full.LexInt.Call.localName_toList' k]; rfl,
      by decide, by decide⟩
  | .retTree _ => ⟨'r', _, by simp [GStmt.text]; rfl, by decide, by decide⟩
  | .retName _ => ⟨'r', _, by simp [GStmt.text]; rfl, by decide, by decide⟩
  | .tree e => by
    obtain ⟨d, r, hd, hd'⟩ := Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree.opText_head e 1
    exact ⟨d, r, by simp [GStmt.text, hd], by rcases hd' with rfl | rfl <;> decide,
      by rcases hd' with rfl | rfl <;> decide⟩

theorem lit_ascii {l : List Char} (h : l.all (fun c => decide (c.toNat < 128)) = true) :
    ∀ x ∈ l, x.toNat < 128 := fun x hx => by simpa using List.all_eq_true.mp h x hx

theorem gtext_ascii (t : Silmaril.Wasm.IntType) : ∀ s : GStmt, ∀ x ∈ s.text t, x.toNat < 128 := by
  have hk : ∀ k, ∀ x ∈ (Convert.localName k).toList, x.toNat < 128 := fun k =>
    Silmaril.Proofs.Wasm.Wax.Full.LexInt.CallModule.text_ascii (.var k)
  have he : ∀ p e, ∀ x ∈ opText p e, x.toNat < 128 := fun p e x hx => by
    simpa using List.all_eq_true.mp
      (Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTreeModule.opText_ascii p e) x hx
  have hy : ∀ x ∈ (tyName t).toList, x.toNat < 128 := by
    cases t <;> exact lit_ascii (by decide)
  intro s x hx
  cases s with
  | call c => exact Silmaril.Proofs.Wasm.Wax.Full.LexInt.CallModule.text_ascii _ x hx
  | letTree k e =>
    simp only [GStmt.text, List.mem_append] at hx
    rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
    · exact lit_ascii (by decide) x hx
    · exact hk k x hx
    · exact lit_ascii (by decide) x hx
    · exact hy x hx
    · exact lit_ascii (by decide) x hx
    · exact he 2 e x hx
  | setTree k e =>
    simp only [GStmt.text, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact hk k x hx
    · exact lit_ascii (by decide) x hx
    · exact he 2 e x hx
  | retTree e =>
    simp only [GStmt.text, List.mem_append] at hx
    rcases hx with hx | hx
    · exact lit_ascii (by decide) x hx
    · exact he 2 e x hx
  | retName k =>
    simp only [GStmt.text, List.mem_append] at hx
    rcases hx with hx | hx
    · exact lit_ascii (by decide) x hx
    · exact hk k x hx
  | tree e => exact he 1 e x hx

open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps in
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree (seg_fixed) in
/-- **Further statements**, each `;\n    s`, before a `;`. -/
theorem seg_grest (t : Silmaril.Wasm.IntType) {src : LexSource} : ∀ (ss : List GStmt)
    {pre post : List Char},
    src.chars.toList = pre ++ ss.flatMap (fun s => ";\n    ".toList ++ s.text t) ++ ';' :: post →
    ∃ n, RunSeg src pre.length
      (pre.length + (ss.flatMap fun s => ";\n    ".toList ++ s.text t).length) n
      (ss.flatMap fun s => .semi :: lexK t s)
  | [], pre, post, h => ⟨0, by simpa using RunSeg.refl (src := src) pre.length⟩
  | s :: ss, pre, post, h => by
    obtain ⟨d, r, hr, hd1, hd2⟩ := gtext_head t s
    generalize hX : ss.flatMap (fun s => ";\n    ".toList ++ s.text t) ++ ';' :: post = X
    obtain ⟨X', hX'⟩ : ∃ X', X = ';' :: X' := by
      cases ss with
      | nil => exact ⟨post, by rw [← hX]; simp⟩
      | cons e' es' => exact ⟨_, by rw [← hX]; simp; rfl⟩
    have hT : src.chars.toList = pre ++ [';', '\n', ' ', ' ', ' ', ' '] ++ s.text t ++ X := by
      rw [h, ← hX]; simp
    have s1 := seg_fixed (src := src) (pre := pre) (s := ";") (t := .semi) (c0 := ';')
      (rest := []) (c := '\n') (post := ' ' :: ' ' :: ' ' :: ' ' :: (s.text t ++ X))
      (by decide) (by decide) (by rw [hT]; simp) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have s2 : RunSeg src (pre ++ [';']).length ((pre ++ [';']).length + 1) 1 [] :=
      RunSeg.skip (step_newline (post := ' ' :: ' ' :: ' ' :: ' ' :: (s.text t ++ X))
        (by rw [hT]; simp)) (by omega)
    have s3 : RunSeg src (pre ++ [';', '\n']).length ((pre ++ [';', '\n']).length + 4) 1 [] :=
      RunSeg.skip (step_spaces (n := 4) (c := d) (post := r ++ X)
        (by decide) (by rw [hT, hr]; simp [List.replicate]) hd1 hd2) (by omega)
    obtain ⟨n4, s4⟩ := seg_gstmt t s (src := src) (pre := pre ++ [';', '\n', ' ', ' ', ' ', ' '])
      (post := X') (by rw [hT, hX'])
    obtain ⟨n5, s5⟩ := seg_grest t ss (src := src)
      (pre := pre ++ [';', '\n', ' ', ' ', ' ', ' '] ++ s.text t) (post := post)
      (by rw [h]; simp)
    refine ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 (by simp)) s3 (by simp))
      s4 (by simp)) s5 (by simp; omega)).congr rfl ?_ rfl (by simp)⟩
    simp; omega

/-- **The body** `s :: ss`, before a `;`. -/
theorem seg_gbody (t : Silmaril.Wasm.IntType) {src : LexSource} (s : GStmt) (ss : List GStmt)
    {pre post : List Char} (h : src.chars.toList = pre ++ gBody t s ss ++ ';' :: post) :
    ∃ n, RunSeg src pre.length (pre.length + (gBody t s ss).length) n
      (lexK t s ++ ss.flatMap fun s => .semi :: lexK t s) := by
  generalize hX : ss.flatMap (fun s => ";\n    ".toList ++ s.text t) ++ ';' :: post = X
  obtain ⟨X', hX'⟩ : ∃ X', X = ';' :: X' := by
    cases ss with
    | nil => exact ⟨post, by rw [← hX]; simp⟩
    | cons e' es' => exact ⟨_, by rw [← hX]; simp; rfl⟩
  obtain ⟨n1, s1⟩ := seg_gstmt t s (src := src) (pre := pre) (post := X')
    (by rw [h, ← hX', ← hX]; simp [gBody])
  obtain ⟨n2, s2⟩ := seg_grest t ss (src := src) (pre := pre ++ s.text t) (post := post)
    (by rw [h]; simp [gBody])
  exact ⟨_, (RunSeg.seq s1 s2 (by simp)).congr rfl (by simp [gBody]; omega) rfl rfl⟩

theorem bodyKinds_g (t : Silmaril.Wasm.IntType) (s : GStmt) (ss : List GStmt) :
    bodyKinds t ((s :: ss).map GStmt.toB) =
      lexK t s ++ (ss.flatMap fun s => .semi :: lexK t s) ++ [.semi] := by
  induction ss generalizing s with
  | nil => simp [bodyKinds, toB_kinds]
  | cons s' ss ih =>
    have := ih s'
    simp only [bodyKinds, List.map_cons, List.flatMap_cons] at this ⊢
    rw [this, toB_kinds]
    simp

open Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Proofs.DU (ascii) in
/-- **Lex** the two-parameter module with a non-empty generated body. -/
theorem lex_gModule (t : Silmaril.Wasm.IntType) (s : GStmt) (ss : List GStmt) :
    ∃ ts, lex (gModText t s ss).toUTF8 = .ok ts ∧
      ts.toList.map (·.tok) = boundModKinds t (bodyKinds t ((s :: ss).map GStmt.toB)) := by
  unfold gModText
  generalize hT : (modPrefix t).toList ++ gBody t s ss ++ ";\n}\n".toList = T
  have ha : ascii (String.ofList T).toList = true := by
    rw [String.toList_ofList, ← hT]
    have hp : (modPrefix t).toList.all (fun c => decide (c.toNat < 128)) = true := by
      cases t <;> decide
    refine List.all_eq_true.mpr fun x hx => ?_
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · simpa using List.all_eq_true.mp hp x hx
    · simp only [gBody, List.mem_append, List.mem_flatMap] at hx
      rcases hx with hx | ⟨e, -, hx⟩
      · simpa using gtext_ascii t s x hx
      · rcases hx with hx | hx
        · have : ";\n    ".toList.all (·.toNat < 128) = true := by decide
          simpa using List.all_eq_true.mp this x hx
        · simpa using gtext_ascii t e x hx
    · simpa using List.all_eq_true.mp (show ";\n}\n".toList.all (·.toNat < 128) = true by decide)
        x hx
  obtain ⟨d, hdec, hX, -⟩ := Proofs.Wasm.Wax.Full.LexInt.StringLit.decode_ascii ha
  rw [String.toList_ofList] at hX
  have hdsize : d.size = T.length := by rw [← hX]; simp
  simp only [lex, hdec, bind, Except.bind]
  generalize (⟨d.map (·.1), d.map (·.2), (String.ofList T).toUTF8.size⟩ : LexSource) = src at hX ⊢
  subst hT
  obtain ⟨c0, r, hr, hc1, hc2⟩ := gtext_head t s
  have s1 := Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTreeModule.seg_prefix (src := src) t (x0 := c0)
    (X := r ++ ss.flatMap (fun e => ";\n    ".toList ++ e.text t) ++ ";\n}\n".toList)
    (by rw [hX]; simp [gBody, hr]) hc1 hc2
  obtain ⟨n2, s2⟩ := seg_gbody t (src := src) s ss (pre := (modPrefix t).toList)
    (post := "\n}\n".toList) (by rw [hX]; simp)
  have s3 := Silmaril.Proofs.Wasm.Wax.Full.LexInt.ManyConst.seg_D (src := src)
    (pre := (modPrefix t).toList ++ gBody t s ss) (X := [])
    (by rw [hX]; simp [Silmaril.Proofs.Wasm.Wax.Full.LexInt.ManyConst.FD])
  have hml := Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTreeModule.modPrefix_length t
  have sg := RunSeg.seq (RunSeg.seq s1 s2 hml.symm) s3 (by simp)
  have hsize : ((modPrefix t).toList ++ gBody t s ss).length + 4 = src.chars.size := by
    rw [← Array.length_toList, hX]; simp; omega
  have hlen : ((modPrefix t).toList ++ gBody t s ss ++ ";\n}\n".toList).length =
      (modPrefix t).toList.length + (gBody t s ss).length + 4 := by simp; omega
  obtain ⟨ts, hrun, hts⟩ := RunSeg.finish sg hsize (d.size + 1 - (54 + n2 + 4))
  rw [show d.size + 2 = (d.size + 1 - (54 + n2 + 4)) + 1 + (54 + n2 + 4) by
    rw [hdsize, hlen, hml]; have := sg.1; simp [hml] at this; omega]
  refine ⟨ts, hrun, ?_⟩
  rw [hts, Silmaril.Proofs.Wasm.Wax.Full.LexInt.BoundCallModule.prefixKinds_eq, bodyKinds_g]
  simp [boundModKinds]

/-! ## Render, lex and parse -/

/-- **Render, then production `parseString`**, the two-parameter module with any non-empty
generated supported body, up to locations. -/
theorem parseString_render_gstmts (t : Silmaril.Wasm.IntType) (s : GStmt) (ss : List GStmt) :
    ∃ str p, Render.render (boundModuleAst t ((s :: ss).map fun s => (s.toB).wax t)) = .ok str ∧
      parseString str = .ok p ∧
      relocModule Loc.dummy p = boundModuleAst t ((s :: ss).map fun s => (s.toB).wax t) := by
  obtain ⟨ts, hl, hk⟩ := lex_gModule t s ss
  obtain ⟨p, hp, hrel⟩ := parseTokens_bstmts ((s :: ss).map GStmt.toB) hk
  refine ⟨_, p, render_gModule t s ss, by simp only [parseString, parseBytes, hl, hp], ?_⟩
  rw [hrel, List.map_map]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BStmtText
