module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Fragment.ParseGrammar
public import Silmaril.Wasm.Wax.Full.Parse.Defs

@[expose] public section

/-! # Proofs: the production `do` block cursor

* `frun_bracedBlock`: `{`, any `stmtList` result, then `}`.
* `frun_blockInstr_do`: the unlabeled `do { … }` block without a block type, from any `stmtList`
  result for its body.
* `frun_blockInstr_do_seq`: the same, with a `StmtSeq` body.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BlockParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse

/-- **A braced block**: `{`, then a production `stmtList` result ending at `}`, then `}`. -/
theorem frun_bracedBlock {ts : Array LToken} {i j n : Nat} {es : List (Instr Loc)}
    {r₀ r : List Token} (h : (KL ts).drop i = .lbrace :: r₀)
    (hs : frun (stmtList ts n) (i + 1) = .ok (es, j)) (hr : (KL ts).drop j = .rbrace :: r) :
    ∃ l, frun (bracedBlock ts (n + 1)) i = .ok (⟨es, l⟩, j + 1) := by
  obtain ⟨s, hs0⟩ := frun_startPos ts i
  obtain ⟨_, he1⟩ := frun_expect (w := "a block") h
  obtain ⟨_, he2⟩ := frun_expect (w := "'}'") hr
  obtain ⟨l, hsp⟩ := frun_spanFrom ts s (j + 1)
  exact ⟨l, by simp only [bracedBlock, frun_bind, hs0, he1, hs, he2, hsp, frun_pure]⟩

/-- **The unlabeled `do` block without a block type**: `do`, then a braced block whose body is a
production `stmtList` result. -/
theorem frun_blockInstr_do {ts : Array LToken} {i j n : Nat} {es : List (Instr Loc)}
    {r₀ r : List Token} (h : (KL ts).drop i = .do_ :: .lbrace :: r₀)
    (hs : frun (stmtList ts n) (i + 2) = .ok (es, j)) (hr : (KL ts).drop j = .rbrace :: r) :
    ∃ lb l, frun (blockInstr ts (n + 2)) i =
      .ok (mkI (.block none { params := [], results := [] } ⟨es, lb⟩) l, j + 1) := by
  obtain ⟨s, hs0⟩ := frun_startPos ts i
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h rfl
  obtain ⟨_, ha, _⟩ := frun_advance h
  have h1 := fdrop_succ h
  obtain ⟨lb, hb⟩ := frun_bracedBlock (n := n) h1 hs hr
  obtain ⟨l, hsp⟩ := frun_spanFrom ts s (j + 1)
  refine ⟨lb, l, ?_⟩
  simp only [blockInstr, frun_bind, hs0, frun_peek h, frun_peek h1,
    show (Token.do_ == Token.quote) = false by decide, Bool.false_eq_true, ↓reduceIte, frun_pure,
    hpk, htok, ha, show startsBlockType Token.lbrace = false by decide, hb, hsp]

/-- The same, with a `StmtSeq` body. -/
theorem frun_blockInstr_do_seq {ts : Array LToken} {i j n : Nat} {es : List (Instr Loc)}
    {r₀ r : List Token} (h : (KL ts).drop i = .do_ :: .lbrace :: r₀)
    (hs : StmtSeq ts n (i + 2) es j) (hr : (KL ts).drop j = .rbrace :: r) :
    ∃ lb l, frun (blockInstr ts (n + 3)) i =
      .ok (mkI (.block none { params := [], results := [] } ⟨es, lb⟩) l, j + 1) :=
  frun_blockInstr_do (n := n + 1) h (stmtList_seq hs hr) hr

/-! ## Typed `do` with a value-type block type -/

/-- A value-type block type `T`: production `blockType` reads it as `{params := [], results := [T]}`.
-/
theorem frun_blockType_val {ts : Array LToken} {i : Nat} {T : SType} {r : List Token}
    (h : (KL ts).drop i = .ident T.name :: r) :
    frun (blockType ts) i = .ok ({ params := [], results := [T.full] }, i + 1) := by
  simp only [blockType, frun_bind, frun_peek h,
    show (Token.ident T.name == Token.lparen) = false by simp, Bool.false_eq_true, ↓reduceIte,
    frun_valType h, frun_pure]

/-- **The unlabeled typed `do` block** `do T { body }`, with a single value-type block type,
from any production `stmtList` result for the body. -/
theorem frun_blockInstr_do_typed {ts : Array LToken} {i j n : Nat} {T : SType}
    {es : List (Instr Loc)} {r₀ r : List Token}
    (h : (KL ts).drop i = .do_ :: .ident T.name :: .lbrace :: r₀)
    (hs : frun (stmtList ts n) (i + 3) = .ok (es, j)) (hr : (KL ts).drop j = .rbrace :: r) :
    ∃ lb l, frun (blockInstr ts (n + 2)) i =
      .ok (mkI (.block none { params := [], results := [T.full] } ⟨es, lb⟩) l, j + 1) := by
  obtain ⟨s, hs0⟩ := frun_startPos ts i
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h rfl
  obtain ⟨_, ha, _⟩ := frun_advance h
  have h1 := fdrop_succ h
  have h2 := fdrop_succ h1
  obtain ⟨lb, hb⟩ := frun_bracedBlock (n := n) h2 hs hr
  obtain ⟨l, hsp⟩ := frun_spanFrom ts s (j + 1)
  refine ⟨lb, l, ?_⟩
  simp only [blockInstr, frun_bind, hs0, frun_peek h, frun_peek h1,
    show (Token.do_ == Token.quote) = false by decide, Bool.false_eq_true, ↓reduceIte, frun_pure,
    hpk, htok, ha, show startsBlockType (Token.ident T.name) = true from rfl,
    frun_blockType_val h1, hb, hsp]

/-- The same, with a `StmtSeq` body. -/
theorem frun_blockInstr_do_typed_seq {ts : Array LToken} {i j n : Nat} {T : SType}
    {es : List (Instr Loc)} {r₀ r : List Token}
    (h : (KL ts).drop i = .do_ :: .ident T.name :: .lbrace :: r₀)
    (hs : StmtSeq ts n (i + 3) es j) (hr : (KL ts).drop j = .rbrace :: r) :
    ∃ lb l, frun (blockInstr ts (n + 3)) i =
      .ok (mkI (.block none { params := [], results := [T.full] } ⟨es, lb⟩) l, j + 1) :=
  frun_blockInstr_do_typed (n := n + 1) h (stmtList_seq hs hr) hr

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BlockParse
