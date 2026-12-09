module

public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree
public import Silmaril.Wasm.Wax.Full.LexInt.Call.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ArgListParse.Thms

@[expose] public section

/-! # Proofs: lex generated names and nested calls

* `funcName_toList`, `localName_toList'`: `f_j` and `x_k` are `f`/`x`, `_`, then the decimal
  digits of the index.
* `seg_name`: such a name, followed by `(` or a `CallFollow` scalar, is one `.ident` token. No
  fixed spelling starts with `f_` or `x_` (`no_fixed_prefix`), so no keyword or operator is longer.
* `seg_gen`, `seg_args`: a nested call `f_j(a₁, …, aₙ)`, followed by a `CallFollow` scalar, is
  read as `GenCall.kinds`. The proof is by mutual structural recursion on the call and its
  argument list.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.LexInt.Call

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree (seg_fixed seg_space)

theorem funcName_toList (j : Nat) :
    (Decompile.Convert.funcName j).toList = 'f' :: '_' :: (toString j).toList := by
  simp [Decompile.Convert.funcName, String.toList_append]; rfl

theorem localName_toList' (k : Nat) :
    (Decompile.Convert.localName k).toList = 'x' :: '_' :: (toString k).toList := by
  simp [Decompile.Convert.localName, String.toList_append]; rfl

theorem no_fixed_prefix : fixedTokens.all (fun p =>
    !['f', '_'].isPrefixOf p.1.toList && !['x', '_'].isPrefixOf p.1.toList) = true := by
  decide

theorem digit_facts {d : Char} (hd : Lex.isDigit d = true) :
    idCont d = true ∧ d.toNat < 128 ∧ d ≠ '\\' := by
  simp only [Lex.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨h0, h9⟩ := hd
  have h0' : 48 ≤ d.toNat := h0
  have h9' : d.toNat ≤ 57 := h9
  refine ⟨?_, by omega, ?_⟩
  · simp [idCont, Identifier.asciiCont, h0, h9]
  · rintro rfl; simp at h9'

/-- A generated name `pc_j`, as one identifier token, followed by any scalar that cannot continue
an identifier and is not `\\`. -/
theorem seg_name_of {src : LexSource} {pre post : List Char} {pc c : Char} (j : Nat)
    (hpc : pc = 'f' ∨ pc = 'x') (hcf : idCont c = false ∧ c ≠ '\\')
    (h : src.chars.toList = pre ++ (pc :: '_' :: (toString j).toList) ++ c :: post) :
    RunSeg src pre.length (pre.length + (pc :: '_' :: (toString j).toList).length) 1
      [.ident (String.ofList (pc :: '_' :: (toString j).toList))] := by
  have hds := decRun_toString j
  have hpre : ∀ p ∈ fixedTokens, ¬ [pc, '_'] <+: p.1.toList := by
    intro p hp hpf
    have := List.all_eq_true.mp no_fixed_prefix p hp
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    rcases hpc with rfl | rfl
    · rw [List.isPrefixOf_iff_prefix.mpr hpf] at this; cases this.1
    · rw [List.isPrefixOf_iff_prefix.mpr hpf] at this; cases this.2
  refine RunSeg.tok (step_ident' h ?_ ?_ ?_ ?_ hcf.1 ?_ ?_ ?_) (by simp) (by simp)
  · rcases hpc with rfl | rfl <;> decide
  · simp
  · rcases hpc with rfl | rfl <;> decide
  · simp only [List.all_cons]
    refine Bool.and_eq_true_iff.mpr ⟨by decide, ?_⟩
    simpa using fun d hd => (digit_facts (hds.2 d hd)).1
  · have hpa : decide (pc.toNat < 128) = true := by rcases hpc with rfl | rfl <;> decide
    simp only [List.all_cons, hpa, Bool.true_and]
    refine Bool.and_eq_true_iff.mpr ⟨by decide, ?_⟩
    simpa using fun d hd => (digit_facts (hds.2 d hd)).2.1
  · intro hm
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
    apply hpre p hp
    rw [hpe, String.toList_ofList]
    exact ⟨_, rfl⟩
  · unfold NoLonger
    refine List.all_eq_true.mpr fun p hp => ?_
    by_cases hl : p.1.toList.length ≤ (pc :: '_' :: (toString j).toList).length
    · exact Bool.or_eq_true_iff.mpr (.inl (decide_eq_true hl))
    · simp only [hl, decide_false, Bool.false_or, Bool.not_eq_true']
      cases hb : (pc :: '_' :: (toString j).toList ++ [c]).isPrefixOf p.1.toList
      · rfl
      · exfalso
        apply hpre p hp
        have := (List.isPrefixOf_iff_prefix.mp hb)
        exact List.IsPrefix.trans ⟨(toString j).toList ++ [c], by simp⟩ this

/-- A generated name `pc_j`, as one identifier token, before `(` or a `CallFollow` scalar. -/
theorem seg_name {src : LexSource} {pre post : List Char} {pc c : Char} (j : Nat)
    (hpc : pc = 'f' ∨ pc = 'x') (hc : c = '(' ∨ CallFollow c)
    (h : src.chars.toList = pre ++ (pc :: '_' :: (toString j).toList) ++ c :: post) :
    RunSeg src pre.length (pre.length + (pc :: '_' :: (toString j).toList).length) 1
      [.ident (String.ofList (pc :: '_' :: (toString j).toList))] := by
  refine seg_name_of j hpc ?_ h
  unfold CallFollow at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide

theorem name_seg {src : LexSource} {pre post : List Char} {c : Char} {x : String} {pc : Char}
    {j : Nat} (hx : x.toList = pc :: '_' :: (toString j).toList) (hpc : pc = 'f' ∨ pc = 'x')
    (hc : c = '(' ∨ CallFollow c) (h : src.chars.toList = pre ++ x.toList ++ c :: post) :
    RunSeg src pre.length (pre.length + x.toList.length) 1 [.ident x] := by
  rw [hx] at h
  have := seg_name j hpc hc h
  rw [← hx, String.ofList_toList] at this
  rw [hx]; rw [hx] at this; exact this

theorem text_head : ∀ g : GenCall, ∃ r, g.text = 'x' :: r ∨ g.text = 'f' :: r
  | .var k => ⟨_, .inl (by rw [GenCall.text, localName_toList'])⟩
  | .call j args => ⟨_, .inr (by rw [GenCall.text, funcName_toList]; rfl)⟩

theorem argsText_head : ∀ (a : GenCall) (as : List GenCall),
    ∃ r, GenCall.argsText (a :: as) = 'x' :: r ∨ GenCall.argsText (a :: as) = 'f' :: r
  | a, [] => by simpa [GenCall.argsText] using text_head a
  | a, b :: r => by
    obtain ⟨r', h⟩ := text_head a
    rcases h with h | h
    · exact ⟨r' ++ ',' :: ' ' :: GenCall.argsText (b :: r), .inl (by simp [GenCall.argsText, h])⟩
    · exact ⟨r' ++ ',' :: ' ' :: GenCall.argsText (b :: r), .inr (by simp [GenCall.argsText, h])⟩

theorem seg_lp {src : LexSource} {pre post : List Char} {d : Char}
    (hd : d = 'x' ∨ d = 'f' ∨ d = ')') (h : src.chars.toList = pre ++ ['('] ++ d :: post) :
    RunSeg src pre.length (pre.length + 1) 1 [.lparen] := by
  rcases hd with rfl | rfl | rfl <;>
  exact seg_fixed (s := "(") (c0 := '(') (rest := []) (by decide) (by decide) h (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem seg_rp {src : LexSource} {pre post : List Char} {c : Char} (hc : CallFollow c)
    (h : src.chars.toList = pre ++ [')'] ++ c :: post) :
    RunSeg src pre.length (pre.length + 1) 1 [.rparen] := by
  unfold CallFollow at hc
  rcases hc with rfl | rfl | rfl | rfl <;>
  exact seg_fixed (s := ")") (c0 := ')') (rest := []) (by decide) (by decide) h (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem seg_comma {src : LexSource} {pre post : List Char}
    (h : src.chars.toList = pre ++ [','] ++ ' ' :: post) :
    RunSeg src pre.length (pre.length + 1) 1 [.comma] :=
  seg_fixed (s := ",") (c0 := ',') (rest := []) (by decide) (by decide) h (by decide)
    (by decide) (by decide) (by decide) (by decide)

mutual
/-- **A nested generated call**, followed by a `CallFollow` scalar. -/
theorem seg_gen : ∀ (g : GenCall) {src : LexSource} {pre post : List Char} {c : Char},
    src.chars.toList = pre ++ g.text ++ c :: post → CallFollow c →
    ∃ n, RunSeg src pre.length (pre.length + g.text.length) n g.kinds
  | .var k, src, pre, post, c, h, hc => by
    simp only [GenCall.text, GenCall.kinds] at h ⊢
    exact ⟨1, name_seg (localName_toList' k) (.inr rfl) (.inr hc) h⟩
  | .call j args, src, pre, post, c, h, hc => by
    simp only [GenCall.text, GenCall.kinds] at h ⊢
    have s1 := name_seg (src := src) (pre := pre) (funcName_toList j) (.inl rfl) (.inl rfl)
      (post := GenCall.argsText args ++ ')' :: c :: post) (by rw [h]; simp)
    have s2 : RunSeg src (pre ++ (Decompile.Convert.funcName j).toList).length
        ((pre ++ (Decompile.Convert.funcName j).toList).length + 1) 1 [.lparen] := by
      cases args with
      | nil =>
        exact seg_lp (d := ')') (post := c :: post) (.inr (.inr rfl))
          (by rw [h]; simp [GenCall.argsText])
      | cons a as =>
        obtain ⟨r, hr⟩ := argsText_head a as
        rcases hr with hr | hr
        · exact seg_lp (d := 'x') (post := r ++ ')' :: c :: post) (.inl rfl) (by rw [h, hr]; simp)
        · exact seg_lp (d := 'f') (post := r ++ ')' :: c :: post) (.inr (.inl rfl))
            (by rw [h, hr]; simp)
    obtain ⟨n3, s3⟩ := seg_args args (src := src)
      (pre := pre ++ (Decompile.Convert.funcName j).toList ++ ['(']) (post := c :: post)
      (by rw [h]; simp)
    have s4 := seg_rp (src := src)
      (pre := pre ++ (Decompile.Convert.funcName j).toList ++ ['('] ++ GenCall.argsText args)
      (post := post) hc (by rw [h]; simp)
    exact ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 (by simp)) s3 (by simp; omega)) s4
      (by simp; omega)).congr rfl (by simp; omega) rfl (by simp)⟩

/-- **Arguments separated by `", "`**, followed by `)`. -/
theorem seg_args : ∀ (as : List GenCall) {src : LexSource} {pre post : List Char},
    src.chars.toList = pre ++ GenCall.argsText as ++ ')' :: post →
    ∃ n, RunSeg src pre.length (pre.length + (GenCall.argsText as).length) n
      (GenCall.argsKinds as)
  | [], src, pre, post, h => by
    refine ⟨0, ?_⟩
    simpa [GenCall.argsText, GenCall.argsKinds] using RunSeg.refl (src := src) pre.length
  | [a], src, pre, post, h => by
    simp only [GenCall.argsText, GenCall.argsKinds] at h ⊢
    exact seg_gen a h (.inr (.inl rfl))
  | a :: b :: r, src, pre, post, h => by
    simp only [GenCall.argsText, GenCall.argsKinds] at h ⊢
    obtain ⟨n1, s1⟩ := seg_gen a (src := src) (pre := pre) (c := ',')
      (post := ' ' :: GenCall.argsText (b :: r) ++ ')' :: post) (by rw [h]; simp)
      (.inr (.inr (.inl rfl)))
    have s2 := seg_comma (src := src) (pre := pre ++ a.text)
      (post := GenCall.argsText (b :: r) ++ ')' :: post) (by rw [h]; simp)
    obtain ⟨r', hr⟩ := argsText_head b r
    have s3 : RunSeg src (pre ++ a.text ++ [',']).length ((pre ++ a.text ++ [',']).length + 1) 1
        [] := by
      rcases hr with hr | hr
      · exact seg_space (d := 'x') (post := r' ++ ')' :: post) (by rw [h, hr]; simp)
          (by decide) (by decide)
      · exact seg_space (d := 'f') (post := r' ++ ')' :: post) (by rw [h, hr]; simp)
          (by decide) (by decide)
    obtain ⟨n4, s4⟩ := seg_args (b :: r) (src := src) (pre := pre ++ a.text ++ [','] ++ [' '])
      (post := post) (by rw [h]; simp)
    exact ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 (by simp)) s3 (by simp; omega)) s4
      (by simp; omega)).congr rfl (by simp; omega) rfl (by simp)⟩
end

/-! ## Rendering -/

@[simp] theorem toStr (s : String) : toString s = s := rfl

theorem intercalate_texts : ∀ as : List GenCall,
    ", ".intercalate (as.map fun a => String.ofList a.text) = String.ofList (GenCall.argsText as)
  | [] => by simp [GenCall.argsText]
  | [a] => by simp [GenCall.argsText]
  | a :: b :: r => by
    have ih := intercalate_texts (b :: r)
    rw [List.map_cons] at ih
    rw [List.map_cons, List.map_cons, String.intercalate_cons_cons, ih]
    rw [← String.toList_inj]
    simp [GenCall.argsText]

mutual
/-- The production renderer prints a generated call as `GenCall.text`, at any level up to
postfix. -/
theorem render_gen (n : Nat) : ∀ (g : GenCall) (p : Nat), p ≤ Render.pPostfix →
    Render.expr n p g.wax = .ok (String.ofList g.text)
  | .var k, p, _ => by
    simp [GenCall.wax, GenCall.text, Decompile.Convert.mk, Instr.noLoc, Instr.ofDesc,
      Decompile.Convert.ident, Render.expr, Render.desc]
    rfl
  | .call j args, p, hp => by
    have hp' : decide (p > Render.pPostfix) = false := by simpa using hp
    simp [GenCall.wax, GenCall.text, Decompile.Convert.mk, Instr.noLoc, Instr.ofDesc,
      Decompile.Convert.ident, Render.expr, Render.desc, render_exprs n args, bind, Except.bind,
      pure, Except.pure, Render.paren, hp', intercalate_texts]
    rw [← String.toList_inj]
    simp [Decompile.Convert.L, Located.noLoc]

/-- The arguments render to their texts, at the argument level. -/
theorem render_exprs (n : Nat) : ∀ as : List GenCall,
    Render.exprs n (GenCall.argsWax as) = .ok (as.map fun a => String.ofList a.text)
  | [] => by simp [GenCall.argsWax, Render.exprs, pure, Except.pure]
  | a :: r => by
    simp [GenCall.argsWax, Render.exprs, render_gen n a Render.pAssign (by decide),
      render_exprs n r, bind, Except.bind, pure, Except.pure]
end

/-! ## Flat calls, as `ArgListParse` consumes them -/

theorem argsKinds_vars : ∀ (k : Nat) (ks : List Nat),
    GenCall.argsKinds ((k :: ks).map GenCall.var) =
      Decompile.Param.ArgListParse.identArgKinds ((k :: ks).map Decompile.Convert.localName)
  | k, [] => by simp [GenCall.argsKinds, GenCall.kinds, Decompile.Param.ArgListParse.identArgKinds]
  | k, k' :: ks => by
    have ih := argsKinds_vars k' ks
    simp only [List.map_cons] at ih ⊢
    simp [GenCall.argsKinds, GenCall.kinds, Decompile.Param.ArgListParse.identArgKinds, ih]

theorem argsWax_vars : ∀ ks : List Nat,
    GenCall.argsWax (ks.map GenCall.var) = (ks.map Decompile.Convert.localName).map
      fun y => Decompile.Convert.mk (.get (Decompile.Convert.ident y))
  | [] => rfl
  | k :: ks => by simp [GenCall.argsWax, GenCall.wax, argsWax_vars ks]

theorem expr_call_vars {ts : Array LToken} {m mp i j k : Nat} {ks : List Nat} {u : Token}
    {r : List Token}
    (h : (Fragment.ParseGrammar.Proofs.GL.KL ts).drop i =
      (GenCall.call j ((k :: ks).map GenCall.var)).kinds ++ u :: r)
    (hu : Decompile.Param.Stops 0 u) :
    ∃ e, Fragment.ParseGrammar.Proofs.GL.frun (Parse.expr ts (m + 5) mp false) i =
        .ok ((e, .call), i + (GenCall.call j ((k :: ks).map GenCall.var)).kinds.length) ∧
      relocInstr Loc.dummy e = (GenCall.call j ((k :: ks).map GenCall.var)).wax := by
  have h' : (Fragment.ParseGrammar.Proofs.GL.KL ts).drop i =
      .ident (Decompile.Convert.funcName j) :: .lparen ::
        (Decompile.Param.ArgListParse.identArgKinds
          ((k :: ks).map Decompile.Convert.localName) ++ .rparen :: u :: r) := by
    rw [h, GenCall.kinds, argsKinds_vars]; simp
  obtain ⟨e, he, hr⟩ := Decompile.Param.ArgListParse.expr_call_idents (m := m) (mp := mp) h' hu
  refine ⟨e, ?_, ?_⟩
  · rw [he, GenCall.kinds, argsKinds_vars]
    simp only [List.map_cons, List.length_cons, List.length_append, List.length_nil]
    congr 2
    omega
  · rw [hr, GenCall.wax, ← List.map_cons, argsWax_vars]

theorem expr_call_nil {ts : Array LToken} {m mp i j : Nat} {u : Token} {r : List Token}
    (h : (Fragment.ParseGrammar.Proofs.GL.KL ts).drop i = (GenCall.call j []).kinds ++ u :: r)
    (hu : Decompile.Param.Stops 0 u) :
    ∃ e, Fragment.ParseGrammar.Proofs.GL.frun (Parse.expr ts (m + 3) mp false) i =
        .ok ((e, .call), i + (GenCall.call j []).kinds.length) ∧
      relocInstr Loc.dummy e = (GenCall.call j []).wax := by
  have h' : (Fragment.ParseGrammar.Proofs.GL.KL ts).drop i =
      .ident (Decompile.Convert.funcName j) :: .lparen :: .rparen :: u :: r := by
    rw [h]; simp [GenCall.kinds, GenCall.argsKinds]
  obtain ⟨e, he, hr⟩ := Decompile.Param.ArgListParse.expr_call_nil (m := m) (mp := mp) h' hu
  exact ⟨e, by simpa [GenCall.kinds, GenCall.argsKinds] using he,
    by rw [hr]; simp [GenCall.wax, GenCall.argsWax]⟩

end Silmaril.Proofs.Wasm.Wax.Full.LexInt.Call
