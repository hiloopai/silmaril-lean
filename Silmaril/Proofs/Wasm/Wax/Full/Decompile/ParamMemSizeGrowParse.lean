module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrowParse.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrow.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
import Silmaril.Wasm.Wax.Full.Decompile.BytesGrammar.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.ExprTailKind.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.ArgListParse.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtBlockParse.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeRoundTrip.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain.Thms

@[expose] public section

/-! # Source parsing for generated memory.size and memory.grow chains

After the receiver, the postfix loop selects the method, reads the arguments and stops
before the enclosing delimiter. Each nested argument costs three units of expression
fuel and adds five tokens. The field proof adds the statement and declaration steps.
The production lexer and field sequence parser discharge the token and fuel premises. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemSizeGrowParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrow
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExprLoop

open Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrowParse

/-! ## Postfix calls and the function cursor -/

private theorem method {ts : Array LToken} {i j n : Nat} {x name : String}
    {u : Token} {r r' : List Token} {args : List (Instr Loc)}
    (h : (KL ts).drop i = .ident x :: .dot :: .ident name :: .lparen :: r)
    (ha : frun (argList ts n) (i + 4) = .ok (args, j))
    (hj : (KL ts).drop j = u :: r') (hu : u = .rparen ∨ u = .semi) :
    ∃ e, frun (expr ts (n + 2) 0 false) i = .ok ((e, .call), j) ∧
      relocInstr Loc.dummy e =
        Convert.method name (Convert.mk (.get (Convert.ident x))) (relocInstrs Loc.dummy args) := by
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨l, hop⟩ := frun_operand_param (n := n) h ⟨by simp, by simp, by simp⟩
  let recv := mkI (.get ⟨x, l⟩) l
  have hd := fdrop_succ h
  have hn := fdrop_succ hd
  have hp := fdrop_succ hn
  obtain ⟨loc, hi⟩ := frun_ident hn
  obtain ⟨span, hspan⟩ := frun_spanFrom ts s (i + 3)
  let get := mkI (.structGet recv ⟨name, loc⟩) span
  have dot : frun (etBody ts n 0 s 0 (recv, .plain)) (i + 1) =
      .ok (.yield (get, .plain), i + 3) := by
    obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) hd rfl
    obtain ⟨_, had, _⟩ := frun_advance hd
    simp only [etBody, frun_bind, hpk, htok, show binOpOf? Token.dot = none from rfl, had,
      frun_accept_no (u := .descriptor) hn (by simp), Bool.false_eq_true, ↓reduceIte,
      hi, frun_accept_no (u := .equal) hp (by simp), hspan]
    rfl
  obtain ⟨last, hl⟩ := frun_spanFrom ts s j
  let res := mkI (.call get args) last
  have app : frun (etBody ts n 0 s 1 (get, .plain)) (i + 3) = .ok (.yield (res, .call), j) := by
    obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) hp rfl
    obtain ⟨_, had, _⟩ := frun_advance hp
    simp only [etBody, frun_bind, hpk, htok, show binOpOf? Token.lparen = none from rfl, had, ha, hl]
    rfl
  have stop : frun (etBody ts n 0 s 2 (res, .call)) j = .ok (.done (res, .call), j) := by
    obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) hj rfl
    rcases hu with rfl | rfl <;> simp only [etBody, frun_bind, hpk, htok] <;> rfl
  obtain ⟨m, hm⟩ : ∃ m, ts.size = m + 2 := by
    have := congrArg List.length h
    simp only [List.length_drop, KL, List.length_map, Array.length_toList, List.length_cons] at this
    exact ⟨ts.size - 2, by omega⟩
  have loop : frun (forIn (List.range' 0 (ts.size + 1)) (recv, Kind.plain)
      (etBody ts n 0 s)) (i + 1) = .ok ((res, .call), j) := by
    rw [hm, List.range'_succ, List.range'_succ, List.range'_succ, frun_forIn_cons, dot]
    simp only
    rw [frun_forIn_cons, app]
    simp only
    rw [frun_forIn_cons, stop]
  refine ⟨res, ?_, ?_⟩
  · simp only [expr, frun_bind, hs, hop, exprTail_eq, ← show recv = mkI (.get ⟨x, l⟩) l from rfl,
      loop, frun_pure]
  · simp only [res, get, recv, mkI, Instr.ofDesc, relocInstr, relocDesc, relocHints]; rfl

private theorem first (e : Chain) : ∃ x r, kinds e = .ident x :: .dot :: r := by
  cases e <;> exact ⟨_, _, rfl⟩

theorem expr_cursor {ts : Array LToken} (e : Chain) {n i : Nat} {u : Token} {r : List Token}
    (hn : (kinds e).length ≤ n) (h : (KL ts).drop i = kinds e ++ u :: r)
    (hu : u = .rparen ∨ u = .semi) :
    ∃ y, frun (expr ts n 0 false) i = .ok ((y, .call), i + (kinds e).length) ∧
      relocInstr Loc.dummy y = e.wax := by
  induction e generalizing n i u r with
  | size x =>
    have hr : (KL ts).drop (i + 4) = .rparen :: u :: r :=
      fdrop_succ (fdrop_succ (fdrop_succ (fdrop_succ h)))
    obtain ⟨y, hy, hw⟩ := method h (ArgListParse.argList_nil (n := n - 3) hr) (fdrop_succ hr) hu
    simp only [kinds, List.length_cons, List.length_nil] at hn
    rw [show n - 3 + 1 + 2 = n by omega] at hy
    exact ⟨y, hy, by simpa [Chain.wax, relocInstrs] using hw⟩
  | grow x d ih =>
    have h0 : (KL ts).drop i = .ident (Convert.memName x.toNat) :: .dot :: .ident "grow" ::
        .lparen :: (kinds d ++ .rparen :: u :: r) := by simpa [kinds] using h
    have hd := fdrop_succ (fdrop_succ (fdrop_succ (fdrop_succ h0)))
    simp only [kinds, List.length_append, List.length_cons, List.length_nil] at hn
    obtain ⟨arg, ha, harg⟩ := ih (n := n - 3) (by omega) hd (.inl rfl)
    obtain ⟨x', rest, hfirst⟩ := first d
    have hr := fdrop_add hd
    have sq : ArgListParse.ArgSeq ts (n - 3) (i + 4) [arg] (i + 4 + (kinds d).length) :=
      ⟨⟨.ident x', .dot, rest ++ .rparen :: u :: r, by rw [hd, hfirst]; rfl, by simp, by decide⟩,
        by rw [hfirst]; simp, ⟨.call, ha⟩, ⟨_, hr⟩⟩
    obtain ⟨y, hy, hw⟩ := method h0 (ArgListParse.argList_seq sq) (fdrop_succ hr) hu
    rw [show n - 3 + 1 + 2 = n by omega] at hy
    refine ⟨y, ?_, by simpa [Chain.wax, relocInstrs, harg] using hw⟩
    rw [hy]; congr 2; simp [kinds]; omega

private theorem decl {ts : Array LToken} {i s : Nat} (a : Wasm.AddrType) {r : List Token}
    (h : (KL ts).drop i = .ident "f_0" :: .colon :: .ident "t_0" :: .lparen :: .rparen ::
      .arrow :: .ident (resultTy a).name :: .lbrace :: r) :
    ∃ l₁ l₂, frun (funDecl ts s) i =
      .ok ((⟨"f_0", l₁⟩, some ⟨"t_0", l₂⟩, some (signature a), false), i + 7) := by
  obtain ⟨l₁, hi⟩ := frun_ident h
  have h1 := fdrop_succ h
  have h2 := fdrop_succ h1
  obtain ⟨l₂, hi2⟩ := frun_ident h2
  have h3 := fdrop_succ h2
  obtain ⟨ft, hft, hp, hr⟩ := FuncTypeParse.funcType_unnamed (ps := []) (R := resultTy a) h3
  have hsig : ft = signature a := by
    obtain ⟨ps, rs⟩ := ft
    have : ps = [] := by simpa using hp
    change rs = [(resultTy a).full] at hr
    subst ps; subst rs; cases a <;> rfl
  rw [hsig] at hft
  change frun (Parse.funcType ts) (i + 3) = .ok (signature a, i + 7) at hft
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i + 7)
  refine ⟨l₁, l₂, ?_⟩
  simp only [funDecl, frun_bind, hi, frun_accept_no (u := .bang) h1 (by simp),
    frun_accept_yes h1, frun_accept_no (u := .bang) h2 (by simp), hi2, Bool.false_eq_true,
    ↓reduceIte, frun_pure, frun_peek h3, beq_self_eq_true, frun_map, hft, hsp, Bool.and_false,
    declSign, liftE, Bool.or_false]

private theorem body {ts : Array LToken} {i n : Nat} (e : Chain) {r : List Token}
    (hn : (kinds e).length ≤ n) (h : (KL ts).drop i = kinds e ++ .semi :: .rbrace :: r) :
    ∃ y, frun (stmtList ts (n + 3)) i = .ok ([y], i + (kinds e).length + 1) ∧
      relocInstr Loc.dummy y = e.wax := by
  obtain ⟨y, hy, hw⟩ := expr_cursor e hn h (.inr rfl)
  obtain ⟨x, rest, hfirst⟩ := first e
  have h2 : (KL ts).drop i = .ident x :: .dot :: (rest ++ .semi :: .rbrace :: r) := by
    rw [h, hfirst]; rfl
  have st := StmtListParse.statement_ident h2 (by decide) (by decide) hy (.inr rfl)
  have hs := fdrop_add h
  have seq := StmtBlockParse.BlkSeq.stmt h2 (StmtListParse.stmtHead_ident x)
    (by rw [hfirst]; simp) st hs (.nil _)
  exact ⟨y, StmtBlockParse.stmtList_blk seq (fdrop_succ hs), hw⟩

theorem fn_cursor (a : Wasm.AddrType) (e : Chain) :
    FieldSeqParse.FieldCursor (fnKinds a e) ((kinds e).length + 5) (fnDecl a e) := by
  intro ts i k r h
  let n := k + (kinds e).length
  have h0 : (KL ts).drop i = .fn :: .ident "f_0" :: .colon :: .ident "t_0" :: .lparen :: .rparen ::
      .arrow :: .ident (resultTy a).name :: .lbrace :: (kinds e ++ .semi :: .rbrace :: r) := by
    simpa [fnKinds] using h
  have hb : (KL ts).drop (i + 8) = .lbrace :: (kinds e ++ .semi :: .rbrace :: r) := by
    exact fdrop_add (l := [.fn, .ident "f_0", .colon, .ident "t_0", .lparen, .rparen,
      .arrow, .ident (resultTy a).name]) h0
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨l₁, l₂, hfd⟩ := decl (s := s) a (fdrop_succ h0)
  obtain ⟨y, hy, hw⟩ := body (n := n) e (by unfold n; omega) (fdrop_succ hb)
  have hr := fdrop_succ (fdrop_add (fdrop_succ hb))
  let j := i + 9 + (kinds e).length + 1
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (j + 1)
  unfold j at hsp
  let field : Located (ModuleField Loc) :=
    ⟨.func ⟨"f_0", l₁⟩ (some ⟨"t_0", l₂⟩) (some (signature a)) (none, [y]) [], sp⟩
  have hd : frun (definition ts (n + 4) s []) i = .ok (field, j + 1) := by
    obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h0 rfl
    obtain ⟨_, hadv, _⟩ := frun_advance h0
    obtain ⟨_, he1⟩ := frun_expect (w := "'{'") hb
    obtain ⟨_, he2⟩ := frun_expect (w := "'}'") hr
    simp only [definition, frun_bind, hs, hpk, htok, hadv, hfd, frun_peek hb,
      show (Token.lbrace == Token.quote) = false by decide, Bool.false_eq_true, ↓reduceIte,
      frun_pure, he1, hy, he2, List.isEmpty_nil, hsp]
    rfl
  refine ⟨field, ?_, ?_⟩
  · obtain ⟨lt2, hpk2, htok2⟩ := frun_tokAt (k := 2) h0 rfl
    have hal := frun_attrList_none (n := n + 3) h0 (by simp)
    rw [show k + ((kinds e).length + 5) = n + 5 by unfold n; omega]
    simp only [moduleField, frun_bind, hs, frun_peek h0, frun_peek2 h0, hpk2, hal, hd, frun_pure]
    congr 2; simp [fnKinds, j]; omega
  · simp [field, fnDecl, funcName_zero, typeName_zero, relocLocatedField, relocField,
      relocInstrs, hw]
    cases a <;> rfl

/-! ## Lexing generated names, calls and the function header -/

open Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip

private theorem memChars (i : Nat) :
    (Convert.memName i).toList = 'm' :: '_' :: Nat.toDigits 10 i := by
  simp [Convert.memName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits]; rfl

private theorem digit (i : Nat) (d : Char) (h : d ∈ Nat.toDigits 10 i) : idCont d = true ∧ d.toNat < 128 := by
  have hd := Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
  simp [Char.isDigit] at hd
  constructor
  · have h0 : '0' ≤ d ∧ d ≤ '9' := hd
    simp [idCont, Identifier.asciiCont, h0.1, h0.2]
  · have h1 : d.toNat ≤ 57 := hd.2
    omega

private theorem memIdent (i : Nat) (c : Char) (hc : idCont c = false) :
    IdentOk (Convert.memName i) c = true := by
  have noPrefix : fixedTokens.all (fun p => !(p.1.toList.take 2 == ['m', '_'])) = true := by decide
  have free : (fixedTokens.map (·.1)).contains (Convert.memName i) = false := by
    rw [Bool.eq_false_iff, ne_eq, List.contains_iff_mem, List.mem_map]
    rintro ⟨p, hp, he⟩
    have h := List.all_eq_true.mp noPrefix p hp
    rw [he, memChars] at h
    simp at h
  have longer : NoLonger ('m' :: '_' :: Nat.toDigits 10 i) c = true := by
    unfold NoLonger
    rw [List.all_eq_true]
    intro p hp
    have h := List.all_eq_true.mp noPrefix p hp
    simp only [Bool.or_eq_true, Bool.not_eq_true']
    right
    rw [Bool.eq_false_iff]
    intro hh
    obtain ⟨_, hx⟩ := List.isPrefixOf_iff_prefix.mp hh
    rw [← hx] at h
    simp at h
  simp only [IdentOk, memChars, free, longer, hc]
  simp [List.all_eq_true, PlainStart]
  exact ⟨⟨⟨by decide, by decide⟩, by decide, (fun x hx => (digit i x hx).1)⟩,
    (fun x hx => (digit i x hx).2)⟩

/-- A production lexer segment with one scalar of lookahead. -/
private def Before (cs : List Char) (ks : List Token) (c : Char) : Prop :=
  ∀ (src : LexSource) (pre post : List Char), src.chars.toList = pre ++ cs ++ c :: post →
    ∃ n, RunSeg src pre.length (pre.length + cs.length) n ks

private theorem Before.then {xs ys : List Char} {ks ls : List Token} {c d : Char}
    (h : Before xs ks c) (g : Before ys ls d) (hfirst : ys.head? = some c := by rfl) :
    Before (xs ++ ys) (ks ++ ls) d := by
  intro src pre post hp
  cases ys with
  | nil => cases hfirst
  | cons b bs =>
    cases hfirst
    obtain ⟨n, hn⟩ := h src pre (bs ++ d :: post) (by rw [hp]; simp)
    obtain ⟨m, hm⟩ := g src (pre ++ xs) post (by rw [hp]; simp)
    refine ⟨n + m, ?_⟩
    simpa [Nat.add_assoc] using RunSeg.seq hn hm (by simp)

private theorem ident (w : String) (c : Char) (hw : IdentOk w c = true) :
    Before w.toList [.ident w] c := by
  intro src pre post h
  unfold IdentOk at hw
  cases hwl : w.toList with
  | nil => rw [hwl] at hw; cases hw
  | cons b bs =>
    rw [hwl] at hw h
    simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hw
    obtain ⟨⟨⟨⟨⟨⟨⟨hp, hs⟩, hr⟩, ha⟩, hns⟩, hl⟩, hb⟩, hc⟩ := hw
    have he : String.ofList (b :: bs) = w := by rw [← hwl, String.ofList_toList]
    have hnf : String.ofList (b :: bs) ∉ fixedTokens.map (·.1) := by simpa [he] using hns
    have st := step_ident' h hp hb hs hr hc ha hnf hl
    rw [he] at st
    exact ⟨1, RunSeg.tok st (by simp) (by simp)⟩

private theorem fixed (b : Char) (bs : List Char) (t : Token) (c : Char)
    (ok : (String.ofList (b :: bs), t) ∈ fixedTokens ∧ PlainStart b = true ∧
      (bs ++ [c]).head?.getD c ≠ '\\' ∧ NoLonger (b :: bs) c = true ∧
      IdentShort (b :: bs) c = true ∧ t ≠ .eof) :
    Before (b :: bs) [t] c := by
  intro src pre post h
  obtain ⟨hm, hp, hb, hl, hi, ht⟩ := ok
  exact ⟨1, RunSeg.tok (step_fixed (by simp) hm h hp hb hl hi) (by simp) ht⟩

private theorem space (n : Nat) (c : Char) (h : 0 < n ∧ c ≠ ' ' ∧ c ≠ '\t') :
    Before (List.replicate n ' ') [] c := by
  intro src pre post hp
  rw [List.length_replicate]
  exact ⟨1, RunSeg.skip (step_spaces h.1 hp h.2.1 h.2.2) (by omega)⟩

private theorem newline (c : Char) : Before ['\n'] [] c := fun _ _ _ h =>
  ⟨1, RunSeg.skip (step_newline h) (by simp)⟩

private theorem textHead (e : Chain) : e.text.toList.head? = some 'm' := by
  cases e <;> simp [Chain.text, memChars]

private theorem closeParen (c : Char) (hc : c = ')' ∨ c = ';') :
    Before [')'] [.rparen] c := by
  rcases hc with rfl | rfl <;> exact fixed ')' [] .rparen _ (by decide)

private theorem lexExpr (e : Chain) (c : Char) (hc : c = ')' ∨ c = ';') :
    Before e.text.toList (kinds e) c := by
  have mem (x : Wasm.MemIdx) := ident (Convert.memName x.toNat) '.' (memIdent _ _ (by decide))
  induction e generalizing c with
  | size x =>
    have h := (mem x).then (fixed '.' [] .dot 's' (by decide))
    have h := h.then (ident "size" '(' (by decide))
    have h := h.then (fixed '(' [] .lparen ')' (by decide))
    simpa [Chain.text, kinds] using h.then (closeParen c hc)
  | grow x d ih =>
    have h := (mem x).then (fixed '.' [] .dot 'g' (by decide))
    have h := h.then (ident "grow" '(' (by decide))
    have h := h.then (fixed '(' [] .lparen 'm' (by decide))
    have h := h.then (ih ')' (.inl rfl)) (textHead d)
    simpa [Chain.text, kinds] using h.then (closeParen c hc)

private def fnText (a : Wasm.AddrType) (e : Chain) :=
  "fn f_0: t_0() -> " ++ (resultTy a).name ++ " {\n    " ++ e.text ++ ";\n}\n"

private theorem fnLex (a : Wasm.AddrType) (e : Chain) :
    TextSeg (fnText a e) (fnKinds a e) := by
  have h := fixed 'f' ['n'] .fn ' ' (by decide)
  have h := h.then (space 1 'f' (by decide))
  have h := h.then (ident "f_0" ':' (by decide))
  have h := h.then (fixed ':' [] .colon ' ' (by decide))
  have h := h.then (space 1 't' (by decide))
  have h := h.then (ident "t_0" '(' (by decide))
  have h := h.then (fixed '(' [] .lparen ')' (by decide))
  have h := h.then (fixed ')' [] .rparen ' ' (by decide))
  have h := h.then (space 1 '-' (by decide))
  have h := h.then (fixed '-' ['>'] .arrow ' ' (by decide))
  have h := h.then (space 1 'i' (by decide))
  have h := h.then (ident (resultTy a).name ' ' (by cases a <;> decide)) (by cases a <;> rfl)
  have h := h.then (space 1 '{' (by decide))
  have h := h.then (fixed '{' [] .lbrace '\n' (by decide))
  have h := h.then (newline ' ')
  have h := h.then (space 4 'm' (by decide))
  have h := h.then (lexExpr e ';' (.inr rfl)) (textHead e)
  have h := h.then (fixed ';' [] .semi '\n' (by decide))
  have h := h.then (newline '}')
  have h := h.then (fixed '}' [] .rbrace '\n' (by decide))
  let cs := ("fn f_0: t_0() -> " ++ (resultTy a).name ++ " {\n    " ++ e.text ++ ";\n}").toList
  have seg : Before cs (fnKinds a e) '\n' := by simpa [cs, fnKinds] using h
  have txt : (fnText a e).toList = cs ++ ['\n'] := by simp [fnText, cs]
  intro src pre rest hp
  rw [txt] at hp
  obtain ⟨n, hn⟩ := seg src pre rest (by rw [hp]; simp)
  have hl := step_newline (pre := pre ++ cs) (post := rest) (by rw [hp]; simp)
  have hs := RunSeg.seq hn (RunSeg.skip hl (by omega)) (by simp)
  refine ⟨n + 1, ?_⟩
  simpa [← String.length_toList, txt, Nat.add_assoc] using hs

/-! ## Composing the type, indexed declarations and function -/

open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse

private theorem asciiFn (a : Wasm.AddrType) (e : Chain) :
    ∀ c ∈ (fnText a e).toList, c.toNat < 128 := by
  have hm (i : Nat) : ∀ c ∈ (Convert.memName i).toList, c.toNat < 128 := by
    intro c hc
    rw [memChars] at hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | hd
    · decide
    · decide
    · exact (digit i c hd).2
  have he : ∀ c ∈ e.text.toList, c.toNat < 128 := by
    induction e with
    | size x =>
      simp only [Chain.text, String.toList_append, List.forall_mem_append]
      exact ⟨hm _, by decide⟩
    | grow x d ih =>
      simp only [Chain.text, String.toList_append, List.forall_mem_append]
      exact ⟨⟨⟨hm _, by decide⟩, ih⟩, by decide⟩
  simp only [fnText, String.toList_append, List.forall_mem_append]
  exact ⟨⟨⟨⟨by decide, by cases a <;> decide⟩, by decide⟩, he⟩, by decide⟩

private def mem (mt : Wasm.MemoryType) (i : Nat) : FieldSeg × String :=
  let x := Convert.memName i
  let a := MemPlain.waxAddr mt.address
  let lo := UInt64.ofNat mt.limits.min.val
  let hi := mt.limits.max.map fun h => UInt64.ofNat h.val
  (MemPlain.memSeg x a lo hi, MemPlain.memText x a lo hi)

private def declarations (ms : List Wasm.MemoryType) (a : Wasm.AddrType) : List (FieldSeg × String) :=
  (FuncTypeParse.typeDeclSeg "t_0" [] (resultTy a),
   FuncTypeRoundTrip.typeDeclText "t_0" [] (resultTy a)) :: ms.zipIdx.map fun (mt, i) => mem mt i

private theorem headers (ms : List Wasm.MemoryType) (a : Wasm.AddrType) :
    ∀ p ∈ declarations ms a, FieldRT p.1 p.2 := by
  intro p hp
  simp only [declarations, List.mem_cons, List.mem_map] at hp
  rcases hp with rfl | ⟨⟨mt, i⟩, _, rfl⟩
  · exact FuncTypeRoundTrip.fieldRT_typeDecl _ _ _ (by decide)
  · exact MemPlain.fieldRT_mem _ _ _ _ (memIdent i ':' (by decide))

private def fields (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (e : Chain) :
    List (FieldSeg × String) :=
  declarations ms a ++ [(⟨fnKinds a e, (kinds e).length + 5, fnDecl a e⟩, fnText a e)]

private theorem targets (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (e : Chain) :
    (fields ms a e).map (fun p => p.1.target) = ast ms a e := by
  have hm (mt : Wasm.MemoryType) (i : Nat) : (mem mt i).1.target = Convert.memField {} i mt := by
    obtain ⟨addr, lim⟩ := mt
    cases addr <;> rfl
  have ht : (FuncTypeParse.typeDeclSeg "t_0" [] (resultTy a)).target = typeDecl a := by
    unfold typeDecl
    rw [typeName_zero]
    cases a <;> rfl
  simp [fields, declarations, ast, Function.comp_def, hm, ht]

private theorem texts (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (e : Chain) :
    String.join ((fields ms a e).map (·.2)) = source ms a e := by
  have ha : (resultTy a).name = MemPlain.atName (MemPlain.waxAddr a) := by cases a <;> rfl
  simp [fields, declarations, source, fnText, mem, Function.comp_def, ha,
    FuncTypeRoundTrip.typeDeclText, FuncTypeRoundTrip.tyListText]

private theorem checks (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (e : Chain)
    (p : FieldSeg × String) (hp : p ∈ fields ms a e) :
    (∀ c ∈ p.2.toList, c.toNat < 128) ∧ TextSeg p.2 p.1.toks ∧ p.1.Ok := by
  simp only [fields, List.mem_append, List.mem_singleton] at hp
  rcases hp with hp | rfl
  · exact (headers ms a p hp).2
  · refine ⟨asciiFn a e, fnLex a e, ⟨.fn, _, rfl, by decide, by decide⟩, ?_, fn_cursor a e⟩
    simp [fnKinds]; omega

theorem parse_source (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (e : Chain) :
    ∃ p, parseString (source ms a e) = .ok p ∧ relocModule Loc.dummy p = ast ms a e := by
  let fs := fields ms a e
  let ps : List TextPiece := fs.map fun p => ⟨p.2, p.1.toks⟩
  have ht : TextPiece.joinText ps = String.join (fs.map (·.2)) := by
    simp [ps, TextPiece.joinText, Function.comp_def]
  have hk : TextPiece.joinKinds ps = segsToks (fs.map (·.1)) := by
    simp [ps, TextPiece.joinKinds, segsToks, List.flatMap_map]
  have hlex : ∀ q ∈ ps, TextSeg q.text q.kinds := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact (checks ms a e p hp).2.1
  have ha : ∀ c ∈ (TextPiece.joinText ps).toList, c.toNat < 128 := by
    rw [ht]
    intro c hc
    simp only [String.toList_join, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨_, ⟨p, hp, rfl⟩, hc⟩ := hc
    exact (checks ms a e p hp).1 c hc
  obtain ⟨ts, hl, hts⟩ := LexInt.lex_join hlex ha
  rw [ht, texts] at hl
  rw [hk] at hts
  have hok : ∀ s ∈ fs.map (·.1), s.Ok := by
    intro s hs
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
    exact (checks ms a e p hp).2.2
  obtain ⟨p, hp, hw⟩ := parseTokens_fieldSeq (ts := ts) hts hok
  refine ⟨p, by simp only [parseString, parseBytes, hl, hp], ?_⟩
  simpa [fs, Function.comp_def, targets] using hw

theorem source_prefix (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (e : Chain)
    (hv : ∀ mt ∈ ms, mt.Valid) (ht : e.Typed ms a) :
    ∃ p, RoundTrip.sourcePrefix (core ms a e) = .ok p ∧
      Render.render (ast ms a e) = .ok (source ms a e) ∧
      parseString (source ms a e) = .ok p ∧ relocModule Loc.dummy p = ast ms a e ∧
      ∀ b, Wasm.Binary.Core.Decode.decodeModule b = .ok (core ms a e) →
        Convert.decompileBytes b = .ok (ast ms a e) := by
  obtain ⟨_, hd, hr⟩ := MemSizeGrow.module_output ms a e hv ht
  obtain ⟨p, hp, he⟩ := parse_source ms a e
  refine ⟨p, ?_, hr, hp, he, fun _ h => decompileBytes_of_decode_decompile h hd⟩
  simp [RoundTrip.sourcePrefix, hd, hr, hp, bind, Except.bind, Except.mapError]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemSizeGrowParse
