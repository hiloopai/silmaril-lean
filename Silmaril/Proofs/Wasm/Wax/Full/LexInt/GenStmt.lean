module

public import Silmaril.Wasm.Wax.Full.LexInt.GenStmt.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.StmtRun

@[expose] public section

/-! # Proofs: every generated body statement is a `StmtLex` statement

* `seg_lname`: `x_k`, before any scalar that is not an identifier character or `\`, is one
  `.ident` token (no fixed spelling starts with `x_`).
* `stmtLex_gen`: each `GStmt` at each integer type. The steps are fixed spellings (`let`, `:`,
  `=`, `return`), single spaces, `x_k`, the type name (`NumModule.seg_tyName`), a generated call
  (`Call.seg_gen`) and an operator tree (`OpTree.seg_opTree`), each before `;`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.LexInt.GenStmt

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree (seg_fixed seg_space seg_opTree opText_head
  head_ne)
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Call (localName_toList' digit_facts no_fixed_prefix)

/-- **`x_k`** before any non-identifier scalar other than `\`. -/
theorem seg_lname {src : LexSource} {pre post : List Char} {c : Char} (k : Nat)
    (hc : idCont c = false) (h : src.chars.toList = pre ++ lname k ++ c :: post) :
    RunSeg src pre.length (pre.length + (lname k).length) 1
      [.ident (Decompile.Convert.localName k)] := by
  have hds := decRun_toString k
  have hpre : ∀ p ∈ fixedTokens, ¬ ['x', '_'] <+: p.1.toList := by
    intro p hp hpf
    have := List.all_eq_true.mp no_fixed_prefix p hp
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    rw [List.isPrefixOf_iff_prefix.mpr hpf] at this; cases this.2
  have hx := localName_toList' k
  rw [lname, hx] at h ⊢
  have hxs : String.ofList ('x' :: '_' :: (toString k).toList) = Decompile.Convert.localName k := by
    rw [← hx, String.ofList_toList]
  rw [← hxs]
  refine RunSeg.tok (step_ident' h (by decide) (by simp) (by decide) ?_ hc ?_ ?_ ?_) (by simp)
    (by simp)
  · simp only [List.all_cons]
    refine Bool.and_eq_true_iff.mpr ⟨by decide, ?_⟩
    simpa using fun d hd => (digit_facts (hds.2 d hd)).1
  · simp only [List.all_cons]
    refine Bool.and_eq_true_iff.mpr ⟨by decide, Bool.and_eq_true_iff.mpr ⟨by decide, ?_⟩⟩
    simpa using fun d hd => (digit_facts (hds.2 d hd)).2.1
  · intro hm
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
    apply hpre p hp
    rw [hpe, String.toList_ofList]
    exact ⟨_, rfl⟩
  · unfold NoLonger
    refine List.all_eq_true.mpr fun p hp => ?_
    by_cases hl : p.1.toList.length ≤ ('x' :: '_' :: (toString k).toList).length
    · exact Bool.or_eq_true_iff.mpr (.inl (decide_eq_true hl))
    · simp only [hl, decide_false, Bool.false_or, Bool.not_eq_true']
      cases hb' : ('x' :: '_' :: (toString k).toList ++ [c]).isPrefixOf p.1.toList
      · rfl
      · exfalso
        apply hpre p hp
        exact List.IsPrefix.trans ⟨(toString k).toList ++ [c], by simp⟩
          (List.isPrefixOf_iff_prefix.mp hb')

theorem lname_head (k : Nat) : ∃ r, lname k = 'x' :: r :=
  ⟨_, by rw [lname, localName_toList']⟩

theorem lname_ascii (k : Nat) : ∀ c ∈ lname k, c.toNat < 128 := by
  intro c hc
  rw [lname, localName_toList'] at hc
  simp only [List.mem_cons] at hc
  rcases hc with rfl | rfl | hc
  · decide
  · decide
  · exact Silmaril.Proofs.Wasm.Wax.Full.LexInt.CallModule.toString_ascii k c hc

section
variable {src : LexSource} {pre post : List Char}

theorem seg_return {d : Char} {X : List Char}
    (h : src.chars.toList = pre ++ "return ".toList ++ d :: X) (hd1 : d ≠ ' ') (hd2 : d ≠ '\t') :
    RunSeg src pre.length (pre.length + 7) 2 [.return_] := by
  have s1 := seg_fixed (src := src) (pre := pre) (s := "return") (t := .return_) (c0 := 'r')
    (rest := ['e', 't', 'u', 'r', 'n']) (c := ' ') (post := d :: X) (by decide) (by decide)
    (by rw [h]; simp) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s2 := seg_space (src := src) (pre := pre ++ "return".toList) (d := d) (post := X)
    (by rw [h]; simp) hd1 hd2
  exact (RunSeg.seq s1 s2 (by simp)).congr rfl (by simp) rfl (by simp)

theorem seg_eqSp {d : Char} {X : List Char}
    (h : src.chars.toList = pre ++ "= ".toList ++ d :: X) (hd1 : d ≠ ' ') (hd2 : d ≠ '\t') :
    RunSeg src pre.length (pre.length + 2) 2 [.equal] := by
  have s1 := seg_fixed (src := src) (pre := pre) (s := "=") (t := .equal) (c0 := '=')
    (rest := []) (c := ' ') (post := d :: X) (by decide) (by decide)
    (by rw [h]; simp) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s2 := seg_space (src := src) (pre := pre ++ ['=']) (d := d) (post := X)
    (by rw [h]; simp) hd1 hd2
  exact (RunSeg.seq s1 s2 (by simp)).congr rfl (by simp) rfl (by simp)

theorem seg_tree (e : OpTree) (h : src.chars.toList = pre ++ opText 0 e ++ ';' :: post) :
    ∃ n, RunSeg src pre.length (pre.length + (opText 0 e).length) n (e.kinds 0) :=
  seg_opTree e 0 h (.inr (.inr (.inr rfl)))
end

theorem tree_head' (e : OpTree) : ∃ d r, opText 0 e = d :: r ∧ d ≠ ' ' ∧ d ≠ '\t' := by
  obtain ⟨d, r, h, hd⟩ := opText_head e 0
  exact ⟨d, r, h, (head_ne hd).1, (head_ne hd).2⟩

theorem tree_ascii (e : OpTree) : ∀ c ∈ opText 0 e, c.toNat < 128 := fun c hc => by
  simpa using List.all_eq_true.mp
    (Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTreeModule.opText_ascii 0 e) c hc

variable {t : Silmaril.Wasm.IntType}

theorem stmtLex_tree (e : OpTree) : StmtLex (GStmt.lex t (.tree e)) := by
  obtain ⟨d, r, hd, h1, h2⟩ := tree_head' e
  exact ⟨⟨d, r, hd, h1, h2⟩, tree_ascii e, fun src pre post h => seg_tree e h⟩

theorem stmtLex_retTree (e : OpTree) : StmtLex (GStmt.lex t (.retTree e)) := by
  obtain ⟨d, r, hd, h1, h2⟩ := tree_head' e
  refine ⟨⟨'r', _, rfl, by decide, by decide⟩, ?_, ?_⟩
  · intro c hc
    simp only [GStmt.lex, List.mem_append] at hc
    rcases hc with hc | hc
    · have : "return ".toList.all (fun c => decide (c.toNat < 128)) = true := by decide
      simpa using List.all_eq_true.mp this c hc
    · exact tree_ascii e c hc
  · intro src pre post h
    have s1 := seg_return (src := src) (pre := pre) (d := d) (X := r ++ ';' :: post)
      (by rw [h]; simp [GStmt.lex, hd]) h1 h2
    obtain ⟨n2, s2⟩ := seg_tree (src := src) (pre := pre ++ "return ".toList) (post := post) e
      (by rw [h]; simp [GStmt.lex])
    exact ⟨_, (RunSeg.seq s1 s2 (by simp)).congr rfl (by simp [GStmt.lex]; omega) rfl
      (by simp [GStmt.lex])⟩

theorem stmtLex_retName (k : Nat) : StmtLex (GStmt.lex t (.retName k)) := by
  obtain ⟨r, hr⟩ := lname_head k
  refine ⟨⟨'r', _, rfl, by decide, by decide⟩, ?_, ?_⟩
  · intro c hc
    simp only [GStmt.lex, List.mem_append] at hc
    rcases hc with hc | hc
    · have : "return ".toList.all (fun c => decide (c.toNat < 128)) = true := by decide
      simpa using List.all_eq_true.mp this c hc
    · exact lname_ascii k c hc
  · intro src pre post h
    have s1 := seg_return (src := src) (pre := pre) (d := 'x') (X := r ++ ';' :: post)
      (by rw [h]; simp [GStmt.lex, hr]) (by decide) (by decide)
    have s2 := seg_lname (src := src) (pre := pre ++ "return ".toList) (post := post) (c := ';') k
      (by decide) (by rw [h]; simp [GStmt.lex])
    exact ⟨_, (RunSeg.seq s1 s2 (by simp)).congr rfl (by simp [GStmt.lex]; omega) rfl
      (by simp [GStmt.lex])⟩

theorem stmtLex_setTree (k : Nat) (e : OpTree) : StmtLex (GStmt.lex t (.setTree k e)) := by
  obtain ⟨d, r, hd, h1, h2⟩ := tree_head' e
  obtain ⟨r', hr⟩ := lname_head k
  refine ⟨⟨'x', r' ++ " = ".toList ++ opText 0 e, by simp [GStmt.lex, hr], by decide,
    by decide⟩, ?_, ?_⟩
  · intro c hc
    simp only [GStmt.lex, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact lname_ascii k c hc
    · have : " = ".toList.all (fun c => decide (c.toNat < 128)) = true := by decide
      simpa using List.all_eq_true.mp this c hc
    · exact tree_ascii e c hc
  · intro src pre post h
    have s1 := seg_lname (src := src) (pre := pre) (c := ' ') (post := "= ".toList ++ opText 0 e ++
      ';' :: post) k (by decide) (by rw [h]; simp [GStmt.lex])
    have s2 := seg_space (src := src) (pre := pre ++ lname k) (d := '=')
      (post := ' ' :: (opText 0 e ++ ';' :: post)) (by rw [h]; simp [GStmt.lex]) (by decide)
      (by decide)
    have s3 := seg_eqSp (src := src) (pre := pre ++ lname k ++ [' ']) (d := d)
      (X := r ++ ';' :: post) (by rw [h]; simp [GStmt.lex, hd]) h1 h2
    obtain ⟨n4, s4⟩ := seg_tree (src := src) (pre := pre ++ lname k ++ " = ".toList) (post := post)
      e (by rw [h]; simp [GStmt.lex])
    exact ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 (by simp)) s3 (by simp; omega)) s4
      (by simp; omega)).congr rfl (by simp [GStmt.lex]; omega) rfl (by simp [GStmt.lex])⟩

theorem tyName_ok (t : Silmaril.Wasm.IntType) : NumModule.tyNameOk (tyName t) = true := by
  cases t <;> decide

theorem tyName_toList (t : Silmaril.Wasm.IntType) :
    ∃ r, (tyName t).toList = 'i' :: r ∧ r.length = 2 := by
  cases t
  · exact ⟨['3', '2'], rfl, rfl⟩
  · exact ⟨['6', '4'], rfl, rfl⟩

theorem stmtLex_letTree (k : Nat) (e : OpTree) : StmtLex (GStmt.lex t (.letTree k e)) := by
  obtain ⟨d, r, hd, h1, h2⟩ := tree_head' e
  obtain ⟨r', hr⟩ := lname_head k
  obtain ⟨rt, hrt, hrtl⟩ := tyName_toList t
  have htl : (tyName t).length = 3 := by rw [← String.length_toList, hrt]; simp [hrtl]
  refine ⟨⟨'l', _, rfl, by decide, by decide⟩, ?_, ?_⟩
  · intro c hc
    simp only [GStmt.lex, List.mem_append] at hc
    rcases hc with ((((hc | hc) | hc) | hc) | hc) | hc
    · have : "let ".toList.all (fun c => decide (c.toNat < 128)) = true := by decide
      simpa using List.all_eq_true.mp this c hc
    · exact lname_ascii k c hc
    · have : ": ".toList.all (fun c => decide (c.toNat < 128)) = true := by decide
      simpa using List.all_eq_true.mp this c hc
    · have : (tyName t).toList.all (fun c => decide (c.toNat < 128)) = true := by
        cases t <;> decide
      simpa using List.all_eq_true.mp this c hc
    · have : " = ".toList.all (fun c => decide (c.toNat < 128)) = true := by decide
      simpa using List.all_eq_true.mp this c hc
    · exact tree_ascii e c hc
  · intro src pre post h
    have s1 := seg_fixed (src := src) (pre := pre) (s := "let") (t := .let_) (c0 := 'l')
      (rest := ['e', 't']) (c := ' ') (post := lname k ++ ": ".toList ++ (tyName t).toList ++
        " = ".toList ++ opText 0 e ++ ';' :: post) (by decide) (by decide)
      (by rw [h]; simp [GStmt.lex]) (by decide) (by decide) (by decide) (by decide) (by decide)
    have s2 := seg_space (src := src) (pre := pre ++ "let".toList) (d := 'x')
      (post := r' ++ ": ".toList ++ (tyName t).toList ++ " = ".toList ++ opText 0 e ++ ';' :: post)
      (by rw [h]; simp [GStmt.lex, hr]) (by decide) (by decide)
    have s3 := seg_lname (src := src) (pre := pre ++ "let ".toList) (c := ':')
      (post := " ".toList ++ (tyName t).toList ++ " = ".toList ++ opText 0 e ++ ';' :: post) k
      (by decide) (by rw [h]; simp [GStmt.lex])
    have s4 := seg_fixed (src := src) (pre := pre ++ "let ".toList ++ lname k) (s := ":")
      (t := .colon) (c0 := ':') (rest := []) (c := ' ')
      (post := (tyName t).toList ++ " = ".toList ++ opText 0 e ++ ';' :: post) (by decide)
      (by decide) (by rw [h]; simp [GStmt.lex]) (by decide) (by decide) (by decide) (by decide)
      (by decide)
    have s5 := seg_space (src := src) (pre := pre ++ "let ".toList ++ lname k ++ [':']) (d := 'i')
      (post := rt ++ " = ".toList ++ opText 0 e ++ ';' :: post)
      (by rw [h]; simp [GStmt.lex, hrt]) (by decide) (by decide)
    have s6 := NumModule.seg_tyName (src := src)
      (pre := pre ++ "let ".toList ++ lname k ++ ": ".toList) (tyName t) (tyName_ok t) (c := ' ')
      (post := "= ".toList ++ opText 0 e ++ ';' :: post) (.inr rfl) (by rw [h]; simp [GStmt.lex])
    have s7 := seg_space (src := src)
      (pre := pre ++ "let ".toList ++ lname k ++ ": ".toList ++ (tyName t).toList) (d := '=')
      (post := ' ' :: (opText 0 e ++ ';' :: post)) (by rw [h]; simp [GStmt.lex]) (by decide)
      (by decide)
    have s8 := seg_eqSp (src := src)
      (pre := pre ++ "let ".toList ++ lname k ++ ": ".toList ++ (tyName t).toList ++ [' ']) (d := d)
      (X := r ++ ';' :: post) (by rw [h]; simp [GStmt.lex, hd]) h1 h2
    obtain ⟨n9, s9⟩ := seg_tree (src := src)
      (pre := pre ++ "let ".toList ++ lname k ++ ": ".toList ++ (tyName t).toList ++ " = ".toList)
      (post := post) e (by rw [h]; simp [GStmt.lex])
    have hlt : (tyName t).toList.length = 3 := by rw [hrt]; simp [hrtl]
    refine ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq
      (RunSeg.seq s1 s2 (by simp)) s3 (by simp)) s4 (by simp; omega)) s5 (by simp; omega))
      s6 (by simp; omega)) s7 (by simp [htl]; omega)) s8 (by simp; omega)) s9
      (by simp [hlt]; omega)).congr rfl (by simp [GStmt.lex, hlt]; omega) rfl
      (by simp [GStmt.lex])⟩

theorem stmtLex_call (c : FlatCall) : StmtLex (GStmt.lex t (.call c)) := by
  obtain ⟨r, hr⟩ := Silmaril.Proofs.Wasm.Wax.Full.LexInt.CallModule.flatCall_head c
  refine ⟨⟨'f', r, by simp [GStmt.lex, hr], by decide, by decide⟩,
    fun x hx => Silmaril.Proofs.Wasm.Wax.Full.LexInt.CallModule.text_ascii _ x hx, ?_⟩
  intro src pre post h
  exact Silmaril.Proofs.Wasm.Wax.Full.LexInt.Call.seg_gen (flatCall c) h (.inr (.inr (.inr rfl)))

theorem stmtLex_gen (t : Silmaril.Wasm.IntType) : ∀ s : GStmt, StmtLex (GStmt.lex t s)
  | .call c => stmtLex_call c
  | .letTree k e => stmtLex_letTree k e
  | .setTree k e => stmtLex_setTree k e
  | .retTree e => stmtLex_retTree e
  | .retName k => stmtLex_retName k
  | .tree e => stmtLex_tree e

end Silmaril.Proofs.Wasm.Wax.Full.LexInt.GenStmt
