module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainFuncSource.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeRoundTrip.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms

/-! # Source round trips for ordered plain memories and one integer function -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainFuncSource

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainFuncSource
open Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps
open FieldRoundTrip FieldSeqParse

public theorem thenBefore {xs ys : List Char} {ks ls : List Token} {c d : Char}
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

private theorem decl {ts : Array LToken} {i s : Nat} (a : Wasm.AddrType) {r : List Token}
    (h : (KL ts).drop i = .ident "f_0" :: .colon :: .ident "t_0" :: .lparen :: .rparen ::
      .arrow :: .ident (resultTy a).name :: .lbrace :: r) :
    ∃ l₁ l₂, frun (funDecl ts s) i =
      .ok ((⟨"f_0", l₁⟩, some ⟨"t_0", l₂⟩, some (MemPlainFunc.signature a), false), i + 7) := by
  obtain ⟨l₁, hi⟩ := frun_ident h
  have h1 := fdrop_succ h
  have h2 := fdrop_succ h1
  obtain ⟨l₂, hi2⟩ := frun_ident h2
  have h3 := fdrop_succ h2
  obtain ⟨ft, hft, hp, hr⟩ := FuncTypeParse.funcType_unnamed (ps := []) (R := resultTy a) h3
  have hsig : ft = MemPlainFunc.signature a := by
    obtain ⟨ps, rs⟩ := ft
    have : ps = [] := by simpa using hp
    change rs = [(resultTy a).full] at hr
    subst ps; subst rs; cases a <;> rfl
  rw [hsig] at hft
  change frun (Parse.funcType ts) (i + 3) = .ok (MemPlainFunc.signature a, i + 7) at hft
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i + 7)
  refine ⟨l₁, l₂, ?_⟩
  simp only [funDecl, frun_bind, hi, frun_accept_no (u := .bang) h1 (by simp),
    frun_accept_yes h1, frun_accept_no (u := .bang) h2 (by simp), hi2, Bool.false_eq_true,
    ↓reduceIte, frun_pure, frun_peek h3, beq_self_eq_true, frun_map, hft, hsp, Bool.and_false,
    declSign, liftE, Bool.or_false]

public theorem fn_cursor (a : Wasm.AddrType) (tokens : List Token) (wax : Instr Loc)
    (budget : Nat) (hbody : BodyCursor budget tokens wax) :
    FieldCursor (fnKinds a tokens) (budget + 5) (MemPlainFunc.fnDecl a wax) := by
  intro ts i k r h
  let n := k + budget
  have h0 : (KL ts).drop i = .fn :: .ident "f_0" :: .colon :: .ident "t_0" :: .lparen :: .rparen ::
      .arrow :: .ident (resultTy a).name :: .lbrace :: (tokens ++ .semi :: .rbrace :: r) := by
    simpa [fnKinds] using h
  have hb : (KL ts).drop (i + 8) = .lbrace :: (tokens ++ .semi :: .rbrace :: r) := by
    exact fdrop_add (l := [.fn, .ident "f_0", .colon, .ident "t_0", .lparen, .rparen,
      .arrow, .ident (resultTy a).name]) h0
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨l₁, l₂, hfd⟩ := decl (s := s) a (fdrop_succ h0)
  obtain ⟨y, hy, hw⟩ := hbody (ts := ts) (n := n) (by unfold n; omega) (fdrop_succ hb)
  have hr := fdrop_succ (fdrop_add (fdrop_succ hb))
  let j := i + 9 + tokens.length + 1
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (j + 1)
  unfold j at hsp
  let field : Located (ModuleField Loc) :=
    ⟨.func ⟨"f_0", l₁⟩ (some ⟨"t_0", l₂⟩) (some (MemPlainFunc.signature a)) (none, [y]) [], sp⟩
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
    rw [show k + (budget + 5) = n + 5 by unfold n; omega]
    simp only [moduleField, frun_bind, hs, frun_peek h0, frun_peek2 h0, hpk2, hal, hd, frun_pure]
    congr 2; simp [fnKinds, j]; omega
  · simp [field, MemPlainFunc.fnDecl, funcName_zero, typeName_zero, relocLocatedField, relocField,
      relocInstrs, hw]
    cases a <;> rfl

public theorem memChars (i : Nat) :
    (Convert.memName i).toList = 'm' :: '_' :: Nat.toDigits 10 i := by
  simp [Convert.memName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits]; rfl

public theorem digit (i : Nat) (d : Char) (h : d ∈ Nat.toDigits 10 i) : idCont d = true ∧ d.toNat < 128 := by
  have hd := Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
  simp [Char.isDigit] at hd
  constructor
  · have h0 : '0' ≤ d ∧ d ≤ '9' := hd
    simp [idCont, Identifier.asciiCont, h0.1, h0.2]
  · have h1 : d.toNat ≤ 57 := hd.2
    omega

public theorem memIdent (i : Nat) (c : Char) (hc : idCont c = false) :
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

public theorem ident (w : String) (c : Char) (hw : IdentOk w c = true) :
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

public theorem fixed (b : Char) (bs : List Char) (t : Token) (c : Char)
    (ok : (String.ofList (b :: bs), t) ∈ fixedTokens ∧ PlainStart b = true ∧
      (bs ++ [c]).head?.getD c ≠ '\\' ∧ NoLonger (b :: bs) c = true ∧
      IdentShort (b :: bs) c = true ∧ t ≠ .eof) :
    Before (b :: bs) [t] c := by
  intro src pre post h
  obtain ⟨hm, hp, hb, hl, hi, ht⟩ := ok
  exact ⟨1, RunSeg.tok (step_fixed (by simp) hm h hp hb hl hi) (by simp) ht⟩

private theorem spaces (n : Nat) (c : Char) (h : 0 < n ∧ c ≠ ' ' ∧ c ≠ '\t') :
    Before (List.replicate n ' ') [] c := by
  intro src pre post hp
  rw [List.length_replicate]
  exact ⟨1, RunSeg.skip (step_spaces h.1 hp h.2.1 h.2.2) (by omega)⟩

private theorem newline (c : Char) : Before ['\n'] [] c := fun _ _ _ h =>
  ⟨1, RunSeg.skip (step_newline h) (by simp)⟩

private theorem fnLex (a : Wasm.AddrType) (text : String) (tokens : List Token)
    (c : Char) (hc : c ≠ ' ' ∧ c ≠ '\t') (hhead : text.toList.head? = some c)
    (hlex : Before text.toList tokens ';') :
    TextSeg (fnText a text) (fnKinds a tokens) := by
  have h := fixed 'f' ['n'] .fn ' ' (by decide)
  have h := thenBefore h (spaces 1 'f' (by decide))
  have h := thenBefore h (ident "f_0" ':' (by decide))
  have h := thenBefore h (fixed ':' [] .colon ' ' (by decide))
  have h := thenBefore h (spaces 1 't' (by decide))
  have h := thenBefore h (ident "t_0" '(' (by decide))
  have h := thenBefore h (fixed '(' [] .lparen ')' (by decide))
  have h := thenBefore h (fixed ')' [] .rparen ' ' (by decide))
  have h := thenBefore h (spaces 1 '-' (by decide))
  have h := thenBefore h (fixed '-' ['>'] .arrow ' ' (by decide))
  have h := thenBefore h (spaces 1 'i' (by decide))
  have h := thenBefore h (ident (resultTy a).name ' ' (by cases a <;> decide)) (by cases a <;> rfl)
  have h := thenBefore h (spaces 1 '{' (by decide))
  have h := thenBefore h (fixed '{' [] .lbrace '\n' (by decide))
  have h := thenBefore h (newline ' ')
  have h := thenBefore h (spaces 4 c ⟨by decide, hc⟩)
  have h := thenBefore h hlex hhead
  have h := thenBefore h (fixed ';' [] .semi '\n' (by decide))
  have h := thenBefore h (newline '}')
  have h := thenBefore h (fixed '}' [] .rbrace '\n' (by decide))
  let cs := ("fn f_0: t_0() -> " ++ (resultTy a).name ++ " {\n    " ++ text ++ ";\n}").toList
  have seg : Before cs (fnKinds a tokens) '\n' := by simpa [cs, fnKinds] using h
  have txt : (fnText a text).toList = cs ++ ['\n'] := by simp [fnText, cs]
  intro src pre rest hp
  rw [txt] at hp
  obtain ⟨n, hn⟩ := seg src pre rest (by rw [hp]; simp)
  have hl := step_newline (pre := pre ++ cs) (post := rest) (by rw [hp]; simp)
  have hs := RunSeg.seq hn (RunSeg.skip hl (by omega)) (by simp)
  refine ⟨n + 1, ?_⟩
  simpa [← String.length_toList, txt, Nat.add_assoc] using hs

private theorem renderFn (a : Wasm.AddrType) (wax : Instr Loc) (text : String)
    (h : Render.stmts 1 [wax] = .ok ("    " ++ text ++ ";\n")) :
    Render.field (MemPlainFunc.fnDecl a wax).desc = .ok (fnText a text) := by
  have hne : "    " ++ text ++ ";\n" ≠ "" := by rw [ne_eq, ← String.toList_inj]; simp
  cases a <;>
    simp [MemPlainFunc.fnDecl, MemPlainFunc.signature, Render.field, Convert.L, Located.noLoc,
      Convert.ident, typeName_zero, funcName_zero, Render.attributes, Render.funcType,
      Render.valType, Render.braced, h, Convert.numType, Render.resultType, Wasm.AddrType.intType,
      bind, Except.bind, pure, Except.pure, String.isEmpty_iff, hne, fnText, resultTy, SType.name]
  all_goals apply String.ext; simp [Render.indent, toString]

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

private def fields (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (wax : Instr Loc)
    (text : String) (tokens : List Token) (budget : Nat) : List (FieldSeg × String) :=
  declarations ms a ++ [(⟨fnKinds a tokens, budget + 5, MemPlainFunc.fnDecl a wax⟩,
    fnText a text)]

public theorem readback (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (wax : Instr Loc)
    (text : String) (tokens : List Token) (c : Char) (hc : c ≠ ' ' ∧ c ≠ '\t')
    (hhead : text.toList.head? = some c) (hascii : ∀ c ∈ text.toList, c.toNat < 128)
    (hlex : Before text.toList tokens ';') (budget : Nat) (hbudget : budget ≤ tokens.length + 1)
    (hparse : BodyCursor budget tokens wax)
    (hrender : Render.stmts 1 [wax] = .ok ("    " ++ text ++ ";\n")) :
    ∃ s p, Render.render (MemPlainFunc.ast ms a wax) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = MemPlainFunc.ast ms a wax := by
  have checks (p : FieldSeg × String) (hp : p ∈ fields ms a wax text tokens budget) : FieldRT p.1 p.2 := by
    simp only [fields, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact headers ms a p hp
    · refine ⟨renderFn a wax text hrender, ?_, fnLex a text tokens c hc hhead hlex,
        ⟨.fn, _, rfl, by decide, by decide⟩, ?_, fn_cursor a tokens wax budget hparse⟩
      · simp only [fnText, String.toList_append, List.forall_mem_append]
        exact ⟨⟨⟨⟨by decide, by cases a <;> decide⟩, by decide⟩, hascii⟩, by decide⟩
      · simp [fnKinds]; omega
  have hm (mt : Wasm.MemoryType) (i : Nat) : (mem mt i).1.target = Convert.memField {} i mt := by
    obtain ⟨addr, lim⟩ := mt
    cases addr <;> rfl
  have ht : (FuncTypeParse.typeDeclSeg "t_0" [] (resultTy a)).target = MemPlainFunc.typeDecl a := by
    unfold MemPlainFunc.typeDecl
    rw [typeName_zero]
    cases a <;> rfl
  have targets : (fields ms a wax text tokens budget).map (fun p => p.1.target) = MemPlainFunc.ast ms a wax := by
    simp [fields, declarations, MemPlainFunc.ast, Function.comp_def, hm, ht]
  simpa only [targets] using parseString_render_fields _ checks

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainFuncSource
