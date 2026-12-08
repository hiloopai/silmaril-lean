module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrowParse.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrow.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
import Silmaril.Wasm.Wax.Full.Decompile.BytesGrammar.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.ExprTailKind.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainFuncSource.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.ArgListParse.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtBlockParse.Thms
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
    FieldSeqParse.FieldCursor (fnKinds a e) ((kinds e).length + 5) (fnDecl a e) :=
  MemPlainFuncSource.fn_cursor a (kinds e) e.wax (kinds e).length (fun hn h => body e hn h)

open Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open MemPlainFuncSource (Before memChars digit memIdent)

private theorem textHead (e : Chain) : e.text.toList.head? = some 'm' := by
  cases e <;> simp [Chain.text, memChars]

private theorem closeParen (c : Char) (hc : c = ')' ∨ c = ';') :
    Before [')'] [.rparen] c := by
  rcases hc with rfl | rfl <;> exact MemPlainFuncSource.fixed ')' [] .rparen _ (by decide)

private theorem lexExpr (e : Chain) (c : Char) (hc : c = ')' ∨ c = ';') :
    Before e.text.toList (kinds e) c := by
  have mem (x : Wasm.MemIdx) := MemPlainFuncSource.ident (Convert.memName x.toNat) '.' (memIdent _ _ (by decide))
  induction e generalizing c with
  | size x =>
    have h := (mem x).then (MemPlainFuncSource.fixed '.' [] .dot 's' (by decide))
    have h := h.then (MemPlainFuncSource.ident "size" '(' (by decide))
    have h := h.then (MemPlainFuncSource.fixed '(' [] .lparen ')' (by decide))
    simpa [Chain.text, kinds] using h.then (closeParen c hc)
  | grow x d ih =>
    have h := (mem x).then (MemPlainFuncSource.fixed '.' [] .dot 'g' (by decide))
    have h := h.then (MemPlainFuncSource.ident "grow" '(' (by decide))
    have h := h.then (MemPlainFuncSource.fixed '(' [] .lparen 'm' (by decide))
    have h := h.then (ih ')' (.inl rfl)) (textHead d)
    simpa [Chain.text, kinds] using h.then (closeParen c hc)

private theorem asciiExpr (e : Chain) : ∀ c ∈ e.text.toList, c.toNat < 128 := by
  have hm (i : Nat) : ∀ c ∈ (Convert.memName i).toList, c.toNat < 128 := by
    intro c hc
    rw [memChars] at hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | hd
    · decide
    · decide
    · exact (digit i c hd).2
  induction e with
  | size x =>
    simp only [Chain.text, String.toList_append, List.forall_mem_append]
    exact ⟨hm _, by decide⟩
  | grow x d ih =>
    simp only [Chain.text, String.toList_append, List.forall_mem_append]
    exact ⟨⟨⟨hm _, by decide⟩, ih⟩, by decide⟩

theorem parse_source (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (e : Chain) :
    ∃ p, parseString (source ms a e) = .ok p ∧ relocModule Loc.dummy p = ast ms a e := by
  obtain ⟨s, p, hr, hp, he⟩ := MemPlainFuncSource.readback ms a e.wax e.text (kinds e) 'm'
    (by decide) (textHead e) (asciiExpr e) (lexExpr e ';' (.inr rfl))
    (kinds e).length (by omega) (fun hn h => body e hn h) (render_body e)
  have hs := Except.ok.inj ((render_source ms a e).symm.trans hr)
  exact ⟨p, hs.symm ▸ hp, he⟩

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
