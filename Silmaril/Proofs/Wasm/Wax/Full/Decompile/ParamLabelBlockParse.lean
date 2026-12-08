module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBlockParse

@[expose] public section

/-! # Proofs: labelled production block cursors -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LabelBlockParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BlockParse

/-- Production `label` reads `'u` when `u` is an identifier or keyword spelling `l`. -/
theorem frun_label {ts : Array LToken} {i : Nat} {u : Token} {l : String} {r : List Token}
    (h : (KL ts).drop i = .quote :: u :: r) (hu : identOrKeyword? u = some l) :
    ∃ ll, frun (label ts) i = .ok (⟨l, ll⟩, i + 2) := by
  obtain ⟨s, hs0⟩ := frun_startPos ts i
  obtain ⟨_, he⟩ := frun_expect (w := "a label") h
  have h1 := fdrop_succ h
  obtain ⟨_, ha, _⟩ := frun_advance h1
  obtain ⟨ll, hsp⟩ := frun_spanFrom ts s (i + 1 + 1)
  exact ⟨ll, by simp only [label, frun_bind, hs0, he, frun_peek h1, hu, ha, hsp, frun_pure]⟩

/-- The label prefix `'u:` of `blockInstr`: after it, the parser is at `i + 3`. -/
theorem frun_labelPrefix {ts : Array LToken} {i : Nat} {u : Token} {l : String} {r : List Token}
    (h : (KL ts).drop i = .quote :: u :: .colon :: r) (hu : identOrKeyword? u = some l) :
    ∃ ll, frun (label ts) i = .ok (⟨l, ll⟩, i + 2) ∧
      (∃ lc, frun (expect ts .colon "':'") (i + 2) = .ok (lc, i + 3)) ∧
      (KL ts).drop (i + 3) = r := by
  obtain ⟨ll, hl⟩ := frun_label h hu
  have h2 := fdrop_succ (fdrop_succ h)
  obtain ⟨lc, hc⟩ := frun_expect (w := "':'") h2
  exact ⟨ll, hl, ⟨lc, hc⟩, fdrop_succ h2⟩

theorem frun_blockInstr_label_do {ts : Array LToken} {i j n : Nat} {u : Token} {l : String}
    {es : List (Instr Loc)} {r₀ r : List Token}
    (h : (KL ts).drop i = .quote :: u :: .colon :: .do_ :: .lbrace :: r₀)
    (hu : identOrKeyword? u = some l)
    (hs : frun (stmtList ts n) (i + 5) = .ok (es, j)) (hr : (KL ts).drop j = .rbrace :: r) :
    ∃ ll lb lo, frun (blockInstr ts (n + 2)) i =
      .ok (mkI (.block (some ⟨l, ll⟩) { params := [], results := [] } ⟨es, lb⟩) lo, j + 1) := by
  obtain ⟨s, hs0⟩ := frun_startPos ts i
  obtain ⟨ll, hl, ⟨lc, hc⟩, h3⟩ := frun_labelPrefix h hu
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h3 rfl
  obtain ⟨_, ha, _⟩ := frun_advance h3
  have h4 := fdrop_succ h3
  obtain ⟨lb, hb⟩ := frun_bracedBlock (n := n) h4 hs hr
  obtain ⟨lo, hsp⟩ := frun_spanFrom ts s (j + 1)
  refine ⟨ll, lb, lo, ?_⟩
  simp only [blockInstr, frun_bind, hs0, frun_peek h, beq_self_eq_true, ↓reduceIte, hl, hc,
    frun_pure, frun_peek h4, hpk, htok, ha, show startsBlockType Token.lbrace = false by decide,
    Bool.false_eq_true, hb, hsp]

theorem frun_blockInstr_label_do_typed {ts : Array LToken} {i j n : Nat} {u : Token}
    {l : String} {T : SType} {es : List (Instr Loc)} {r₀ r : List Token}
    (h : (KL ts).drop i = .quote :: u :: .colon :: .do_ :: .ident T.name :: .lbrace :: r₀)
    (hu : identOrKeyword? u = some l)
    (hs : frun (stmtList ts n) (i + 6) = .ok (es, j)) (hr : (KL ts).drop j = .rbrace :: r) :
    ∃ ll lb lo, frun (blockInstr ts (n + 2)) i =
      .ok (mkI (.block (some ⟨l, ll⟩) { params := [], results := [T.full] } ⟨es, lb⟩) lo,
        j + 1) := by
  obtain ⟨s, hs0⟩ := frun_startPos ts i
  obtain ⟨ll, hl, ⟨lc, hc⟩, h3⟩ := frun_labelPrefix h hu
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h3 rfl
  obtain ⟨_, ha, _⟩ := frun_advance h3
  have h4 := fdrop_succ h3
  have h5 := fdrop_succ h4
  obtain ⟨lb, hb⟩ := frun_bracedBlock (n := n) h5 hs hr
  obtain ⟨lo, hsp⟩ := frun_spanFrom ts s (j + 1)
  refine ⟨ll, lb, lo, ?_⟩
  simp only [blockInstr, frun_bind, hs0, frun_peek h, beq_self_eq_true, ↓reduceIte, hl, hc,
    frun_pure, frun_peek h4, hpk, htok, ha,
    show startsBlockType (Token.ident T.name) = true from rfl, frun_blockType_val h4, hb, hsp]

theorem frun_blockInstr_label_loop {ts : Array LToken} {i j n : Nat} {u : Token} {l : String}
    {es : List (Instr Loc)} {r₀ r : List Token}
    (h : (KL ts).drop i = .quote :: u :: .colon :: .loop :: .lbrace :: r₀)
    (hu : identOrKeyword? u = some l)
    (hs : frun (stmtList ts n) (i + 5) = .ok (es, j)) (hr : (KL ts).drop j = .rbrace :: r) :
    ∃ ll lb lo, frun (blockInstr ts (n + 2)) i =
      .ok (mkI (.loop (some ⟨l, ll⟩) { params := [], results := [] } ⟨es, lb⟩) lo, j + 1) := by
  obtain ⟨s, hs0⟩ := frun_startPos ts i
  obtain ⟨ll, hl, ⟨lc, hc⟩, h3⟩ := frun_labelPrefix h hu
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h3 rfl
  obtain ⟨_, ha, _⟩ := frun_advance h3
  have h4 := fdrop_succ h3
  obtain ⟨lb, hb⟩ := frun_bracedBlock (n := n) h4 hs hr
  obtain ⟨lo, hsp⟩ := frun_spanFrom ts s (j + 1)
  refine ⟨ll, lb, lo, ?_⟩
  simp only [blockInstr, frun_bind, hs0, frun_peek h, beq_self_eq_true, ↓reduceIte, hl, hc,
    frun_pure, frun_peek h4, hpk, htok, ha, show startsBlockType Token.lbrace = false by decide,
    Bool.false_eq_true, hb, hsp]

theorem frun_blockInstr_label_loop_typed {ts : Array LToken} {i j n : Nat} {u : Token}
    {l : String} {T : SType} {es : List (Instr Loc)} {r₀ r : List Token}
    (h : (KL ts).drop i = .quote :: u :: .colon :: .loop :: .ident T.name :: .lbrace :: r₀)
    (hu : identOrKeyword? u = some l)
    (hs : frun (stmtList ts n) (i + 6) = .ok (es, j)) (hr : (KL ts).drop j = .rbrace :: r) :
    ∃ ll lb lo, frun (blockInstr ts (n + 2)) i =
      .ok (mkI (.loop (some ⟨l, ll⟩) { params := [], results := [T.full] } ⟨es, lb⟩) lo,
        j + 1) := by
  obtain ⟨s, hs0⟩ := frun_startPos ts i
  obtain ⟨ll, hl, ⟨lc, hc⟩, h3⟩ := frun_labelPrefix h hu
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h3 rfl
  obtain ⟨_, ha, _⟩ := frun_advance h3
  have h4 := fdrop_succ h3
  have h5 := fdrop_succ h4
  obtain ⟨lb, hb⟩ := frun_bracedBlock (n := n) h5 hs hr
  obtain ⟨lo, hsp⟩ := frun_spanFrom ts s (j + 1)
  refine ⟨ll, lb, lo, ?_⟩
  simp only [blockInstr, frun_bind, hs0, frun_peek h, beq_self_eq_true, ↓reduceIte, hl, hc,
    frun_pure, frun_peek h4, hpk, htok, ha,
    show startsBlockType (Token.ident T.name) = true from rfl, frun_blockType_val h4, hb, hsp]

theorem frun_blockInstr_label_if_typed {ts : Array LToken} {i q j₁ j₂ n : Nat} {u : Token}
    {l : String} {T : SType} {c : Instr Loc} {k : Kind} {es₁ es₂ : List (Instr Loc)}
    {r₀ r₁ r₂ r : List Token}
    (h : (KL ts).drop i = .quote :: u :: .colon :: .if_ :: r₀)
    (hu : identOrKeyword? u = some l)
    (hc : frun (expr ts (n + 1) 0 false) (i + 4) = .ok ((c, k), q))
    (hq : (KL ts).drop q = .fatarrow :: .ident T.name :: .lbrace :: r₁)
    (hs₁ : frun (stmtList ts n) (q + 3) = .ok (es₁, j₁))
    (hr₁ : (KL ts).drop j₁ = .rbrace :: .else_ :: .lbrace :: r₂)
    (hs₂ : frun (stmtList ts n) (j₁ + 3) = .ok (es₂, j₂))
    (hr₂ : (KL ts).drop j₂ = .rbrace :: r) :
    ∃ ll l₁ l₂ lo, frun (blockInstr ts (n + 2)) i =
      .ok (mkI (.if_ (some ⟨l, ll⟩) { params := [], results := [T.full] } c ⟨es₁, l₁⟩
        (some ⟨es₂, l₂⟩)) lo, j₂ + 1) := by
  obtain ⟨s, hs0⟩ := frun_startPos ts i
  obtain ⟨ll, hl, ⟨lc, hcol⟩, h3⟩ := frun_labelPrefix h hu
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h3 rfl
  obtain ⟨_, ha, _⟩ := frun_advance h3
  have hq1 := fdrop_succ hq
  have hq2 := fdrop_succ hq1
  have hb1 : (KL ts).drop (q + 1 + 1) = .lbrace :: r₁ := hq2
  obtain ⟨l₁, hbr₁⟩ := frun_bracedBlock (n := n) hb1 hs₁ hr₁
  have he1 := fdrop_succ hr₁
  have he2 := fdrop_succ he1
  obtain ⟨l₂, hbr₂⟩ := frun_bracedBlock (n := n) he2 hs₂ hr₂
  obtain ⟨lo, hsp⟩ := frun_spanFrom ts s (j₂ + 1)
  refine ⟨ll, l₁, l₂, lo, ?_⟩
  simp only [blockInstr, frun_bind, hs0, frun_peek h, beq_self_eq_true, ↓reduceIte, hl, hcol,
    frun_pure, hpk, htok, ha, hc, frun_accept_yes hq, frun_blockType_val hq1, hbr₁,
    frun_accept_yes he1, frun_map, hbr₂, hsp]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LabelBlockParse
